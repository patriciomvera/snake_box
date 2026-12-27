import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s36375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 9002902910864219226148) (lf 57349)) (node (lf 972878684850651272) (lf 5829873768000938803216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 8560117987306438590472) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13355901063) (lf 774708755769425936) (lf 7969930296323065118788) (lf 13355901063)) (node (lf 15637880997) (lf 6346382606463792283672) (lf 15637880997) (lf 15637880997)) (node (lf 15906513093) (lf 963875879145504832) (lf 15906513093) (lf 15906513093)) (node (lf 16577781927) (lf 1153051256375050252) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 107212853329948) (lf 1153055660998295662) (lf 96216999387275)) (node (lf 368657) (lf 6420178592157042720796) (lf 368657) (lf 368657)) (node (lf 134704738771093) (lf 9932333076) (lf 134704738771093) (lf 134704738771093)) (node (lf 1112522164304265398) (lf 7674674278363839266836) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954848892909928580) (lf 105557613084724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565532897432) (lf 783713201413275678) (lf 105565532897432) (lf 105565532897432)) (node (lf 119311441764505) (lf 1107994370387132486) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 127555697705016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3490135) (lf 7969885243834116915238) (lf 1597575)) (node (lf 8117414155484147122316) (lf 7822131135164449013776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 7896071250339426730030) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 9076689871766028861448) (lf 1990885) (lf 1990885))) (node (node (lf 10268844169) (lf 107212048023568) (lf 1153052359644790852) (lf 10268844169)) (node (lf 15772016811) (lf 711652309242986520) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806791) (lf 698134917183275016) (lf 61028331806791) (lf 61028331806791)) (node (lf 130307833233580) (lf 134149948997646) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140973577) (lf 819741998096760862) (lf 1140973577) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 7895981168451274506268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 11007123492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852630109) (lf 127553416003606) (lf 7852630109) (lf 7852630109))) (node (node (lf 118207768879251) (lf 954863187500105782) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 8264961087021922041886) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 5239505895649074839560) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 118760544075846) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 417827) (lf 783705505234534416) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 963870381587218484) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 8781713103371979554824) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887580933094851559428) (lf 819744752580083736) (lf 8781695123058330501190) (lf 9887580933094851559428)) (node (lf 846771849111306380) (lf 783709902878392344) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465169) (lf 140747891343368) (lf 5436465169) (lf 5436465169)) (node (lf 860241) (lf 7674728318260832927758) (lf 860241) (lf 860241))) (node (node (lf 1204243) (lf 94561490010147) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1008892084880834588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 8707800033984021921814) (lf 17248821441) (lf 17248821441))) (node (node (lf 7896026205551489900690) (lf 5235081251) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12684992669) (lf 7084333445201925619756) (lf 12684992669) (lf 12684992669)) (node (lf 761885) (lf 7674512142180183867400) (lf 761885) (lf 761885)) (node (lf 3375413) (lf 134154915053656) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 8707836081472738623544) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 864770298124697616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745161) (lf 1008923970718318644) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 129751768203276) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988677) (lf 774704902311346204) (lf 8781713142954398154832) (lf 11610988677)) (node (lf 131403384971407) (lf 8264961083723387158552) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610181) (lf 140747891376140) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852433461) (lf 7674521155976508391444) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 963864889196724268) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 963856087936253980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 936849887965347896) (lf 6510288983) (lf 6510288983)) (node (lf 3547567) (lf 17181212708) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252196339615170568) (lf 1008922875703066708) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819226783) (lf 7896026213243641315372) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 6125057697579801018376) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 17181868148) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 1153049058962374692) (lf 155659)) (node (lf 1302683) (lf 7084252365015470014480) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 95662746533934) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 7969876220142187741192) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 40133852274697) (lf 783705504496336912) (lf 9002947964452679057476) (lf 40133852274697)) (node (lf 127555698213028) (lf 7084252369413516525592) (lf 127555698213028) (lf 127555698213028)) (node (lf 15906513037) (lf 1008911876090347584) (lf 15906513037) (lf 15906513037)) (node (lf 15638249700) (lf 6124994650483552600078) (lf 15638249700) (lf 15638249700))) (node (node (lf 96217938911371) (lf 963856087936163868) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 711654507863588892) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 936833944576983060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986815065) (lf 7674737328758622568468) (lf 7986815065) (lf 7986815065))) (node (node (lf 30238650343447) (lf 10939383860) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 819741997224329246) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 1071971070926241872) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3375389) (lf 135252279214136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3440987) (lf 7969930279830390702118) (lf 1335443)) (node (lf 10551960982613777399830) (lf 774698304234946576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 98530627489893313900199942) (lf 963865983540854830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 8707800026287440527368) (lf 1990887) (lf 1990887))) (node (node (lf 80396297311661228071944203) (lf 1008885487811190800) (lf 8707800060372300988486) (lf 80396297311661228071944203)) (node (lf 3020251149) (lf 6420241640352802766872) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929465414) (lf 10402988040) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 6789140487533087719438) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 89620801503262) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 7084333436405832597532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 13154607172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208914457788476) (lf 8560027923010472411158) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615582834823) (lf 1008906378532118582) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 7896071241543333707806) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 8707493781512778776584) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 135253218738246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3408241) (lf 7674737348549831868472) (lf 11074084997)) (node (lf 1466531) (lf 819734300642934800) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 954868679756480564) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 1153052355618258952) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 83567716098072) (lf 1153051260267364422) (lf 9731940491)) (node (lf 8707709974640019669132) (lf 8264925054926368129048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 10403020812) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 8707800029585975410702) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 819749693805658147) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 7822239228152575868956) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1071946881670430756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 9002983967960930648086) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 116553870278723) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 7895990184446622285868) (lf 4362592303) (lf 4362592303)) (node (lf 1810645) (lf 90169080578056) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 130857453863016) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 8781695115361749106744) (lf 4764852231)) (node (lf 11745419399) (lf 8265006115321614434320) (lf 11745419399) (lf 11745419399)) (node (lf 99135754527527676485861384) (lf 7896071254737473241142) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 7305649320498383061004) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204107) (lf 878297595318222876) (lf 1153052360450097232) (lf 17043571204107)) (node (lf 1071952929991475342) (lf 8265006119719660945432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 738675560569667598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706416615636) (lf 107762072190996) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 83418980840614172431630340) (lf 95668450787374) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 8265105201110486532124) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 972885282054144068) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 114360350015526) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507029) (lf 5756068777307456864272) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441187619047702584) (lf 7822284272944942678060) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 8781388844198808289288) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 8707691955289546227748) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1153022670817132582) (lf 1106053)) (node (lf 10478164998020038606868) (lf 7895909104260166680592) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940559313576148996) (lf 7084369475098456277038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214430691536) (lf 9002893888271801679880) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9740205143287027277830) (lf 819744752043212816) (lf 8707836088069808390212) (lf 9740205143287027277830)) (node (lf 127555698196616) (lf 7895909108658213191704) (lf 127555698196616) (lf 127555698196616)) (node (lf 15906611341) (lf 117653516173384) (lf 15906611341) (lf 15906611341)) (node (lf 16040943787) (lf 101164599672846) (lf 16040943787) (lf 16040943787))) (node (node (lf 783705509597364358) (lf 1008913529384468508) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308953267) (lf 8264852999531353325596) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 747682760361295894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 9076734914359372414996) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836371475) (lf 117658683621428) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 954849988058710046) (lf 1564861) (lf 1564861)) (node (lf 123159866671256) (lf 1071975468972752984) (lf 123159866671256) (lf 123159866671256)) (node (lf 3522845) (lf 118760409858116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3318163) (lf 1153035864956862502) (lf 872488965)) (node (lf 999886538786652302) (lf 774698305979777040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126458200121538) (lf 1008901980485697582) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925315) (lf 1153035862943596552) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 734173610880778264) (lf 1153035867104346182) (lf 13624270987)) (node (lf 4094009381) (lf 774702703623634968) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929432590) (lf 882790748243132424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976913) (lf 8560027918612425900046) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059469) (lf 954849988058832926) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 7895990175650529263644) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881991) (lf 14496784472) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249001663) (lf 8781397859094644441110) (lf 17249001663) (lf 17249001663))) (node (node (lf 118208171532435) (lf 105564055650368) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 963857187447832606) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 6124958618387998687240) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 129756331606096) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 9002902921859335503928) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 954842291477315600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 116553870278708) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 7674485122781442850828) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 954846689523949592) (lf 8707836094666878156880) (lf 86321394720901)) (node (lf 3154436111) (lf 83568118628376) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 882790748511567884) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 8707836058382994440206) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7748434236364146507923) (lf 94562832187427) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 7822284264148849655836) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 891803996086911014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 107763145932836) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301641) (lf 123151745351747) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228243487) (lf 94562832252972) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 108860778528776) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 130857722298476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9076897063737167347768) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 1008885487811231760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 963870381587365942) (lf 1663115) (lf 1663115)) (node (lf 16040927463) (lf 7969741114352389636108) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 878301993364799516) (lf 9076897081329353392216) (lf 43433863553039)) (node (lf 4362461229) (lf 1008889885857742872) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771155) (lf 891797947900542990) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986798679) (lf 127553281785876) (lf 7986798679) (lf 7986798679))) (node (node (lf 86321931657349) (lf 95668450951214) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 7084324430306089467934) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 1107993270875504708) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 130853024677926) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 684626311687372816) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 954857684640268332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348696) (lf 7674593206973476683784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3342661) (lf 8560172045895129923620) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 8707745999584586399782) (lf 1597573)) (node (lf 846763051944411276) (lf 711647909451644944) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295801989) (lf 8264961095818015064110) (lf 14295801989) (lf 14295801989)) (node (lf 942147) (lf 7969885227341442498568) (lf 942147) (lf 942147))) (node (node (lf 10268778631) (lf 89619861930000) (lf 1153049061109858372) (lf 10268778631)) (node (lf 11745468587) (lf 711652307498156056) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472298791052) (lf 1008923970718318664) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 893029) (lf 118756785979406) (lf 893029) (lf 893029))) (node (node (lf 1187857) (lf 878297595452440606) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 7084324429206577840156) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 972862741730230294) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825528) (lf 101165136543766) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47832447049751) (lf 123158389325876) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 819741998432305182) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1108013062084804712) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 134153572876356) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1153051258119880742) (lf 1409392645)) (node (lf 1335331) (lf 783705503489703952) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 864791188308672564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 9002983960264349253640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 783715955561054232) (lf 9002983994349209714758) (lf 24740957888523)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 1044920334828765192) (lf 5436465225) (lf 5436465225)) (node (lf 909393) (lf 7674593210272011567118) (lf 909393) (lf 909393))) (node (node (lf 936828446616682632) (lf 1008893184392585246) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638307581975) (lf 85766739230748) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 16375832692) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753999085758) (lf 7674728322658879438870) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 118209782210711) (lf 954868679756505152) (lf 118209782210711) (lf 118209782210711)) (node (lf 499757) (lf 7896161313535881281566) (lf 499757) (lf 499757)) (node (lf 794717) (lf 9002650693891923230728) (lf 794717) (lf 794717)) (node (lf 3457325) (lf 17181573200) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 8707800052675719594040) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 819734301850910736) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 117653516173364) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 108861046964236) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537279629) (lf 734173611149213724) (lf 1153040265822011472) (lf 10537279629)) (node (lf 61026049777679) (lf 7084369463003828371480) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 958565) (lf 1153040261392826382) (lf 958565) (lf 958565))) (node (node (lf 29139004465171) (lf 94568939372588) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 954848888547246108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 1098969578946330662) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 127554355527716) (lf 3416479) (lf 3416479))) (node (node (lf 48929945329673) (lf 123151745400899) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 1008900880973856812) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 129751499767816) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 134156391448686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 734172510832263184) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 12416508041) (lf 7896161305839299887120) (lf 12416508041) (lf 12416508041)) (node (lf 15906463941) (lf 8265096208204882935862) (lf 15906463941) (lf 15906463941)) (node (lf 16577847527) (lf 7969885229540465754124) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 85766739353628) (lf 1153051262549065832) (lf 43433863667727)) (node (lf 532527) (lf 7896161310237346398232) (lf 532527) (lf 532527)) (node (lf 134705007239381) (lf 1071941932995690510) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880247) (lf 17181081620) (lf 16577880247) (lf 16577880247))) (node (node (lf 702645114753925252) (lf 1008901984982138926) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953526455) (lf 7895981169550786134046) (lf 12953526455) (lf 12953526455)) (node (lf 53332287234073) (lf 1044943975603830854) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 107764488110136) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 684626313432203280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 963864884029276204) (lf 140750441906360) (lf 140750441906360)) (node (lf 123710025179345) (lf 1153012773199069192) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 7969885242734605287460) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3457353) (lf 8560262117887677497380) (lf 548869)) (node (lf 237595) (lf 6346382602065745772560) (lf 237595) (lf 237595)) (node (lf 680003) (lf 819750793317351470) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 1153022668803866632) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13356032135) (lf 774698305241579536) (lf 8560226106682844512324) (lf 13356032135)) (node (lf 15637717129) (lf 6420169582758764707864) (lf 15637717129) (lf 15637717129)) (node (lf 14027366541) (lf 1008911876090298432) (lf 14027366541) (lf 14027366541)) (node (lf 15503777959) (lf 6051198666989325418510) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 954852741669879836) (lf 87420906365063) (lf 87420906365063)) (node (lf 532497) (lf 711654506521411612) (lf 532497) (lf 532497)) (node (lf 134705007206597) (lf 747682760227078164) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913385) (lf 9002839851673342902292) (lf 7986913385) (lf 7986913385))) (node (node (lf 954848893111279748) (lf 10939334708) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 516157) (lf 7822203200455068467230) (lf 516157) (lf 516157)) (node (lf 123709622509721) (lf 140750777180230) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277079) (lf 129754720993336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3539287) (lf 8707755006783841157158) (lf 1204363)) (node (lf 1302559) (lf 7895918111459421437968) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 8265006131814288850990) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876163) (lf 1153030365385375752) (lf 1876163) (lf 1876163))) (node (node (lf 684626317392527492) (lf 954842291477438480) (lf 1153055658179723332) (lf 684626317392527492)) (node (lf 8633859947400709554314) (lf 7822131139562495524888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 698136016694919176) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 864777994370547742) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 8264916049926136627228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 11141341222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208914994790492) (lf 130851950936086) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 87421443301511) (lf 954863182198366262) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 864777994706092062) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 76974940848136) (lf 1810643) (lf 1810643)) (node (lf 3260709) (lf 127556637229126) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 8781532985775163473976) (lf 4630814725)) (node (lf 1351843) (lf 7822203192758487072784) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 1008906378532012084) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 9003074032256896827400) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 819738699561877528) (lf 1153049061244076102) (lf 9887652990688889487364)) (node (lf 1062952877763674276) (lf 783709903281045528) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 698136016963354636) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 7674737325460087685134) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1543675923) (lf 94568939159596) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 7084369465202851627036) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 882795697320525860) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248813248) (lf 9002947939163911618582) (lf 17248813248) (lf 17248813248))) (node (node (lf 7896026202252887867526) (lf 10939383880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565801250972) (lf 783720897994670124) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101305045) (lf 8707529810309797806088) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 135254426697816) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 9002983986652628320312) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 864770298527350800) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877828) (lf 864791188845625398) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 134149814779916) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611119757) (lf 878296495806578716) (lf 9003074071839315427408) (lf 11611119757)) (node (lf 131403384938639) (lf 864774696171208728) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 698139315632504846) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615636) (lf 8707538824106122330132) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46732801155093) (lf 1008900880973979692) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1008892084881047580) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1098979474550980664) (lf 53332287348761) (lf 53332287348761)) (node (lf 3383707) (lf 101166210285606) (lf 3383707) (lf 3383707))) (node (node (lf 10330573028832560988168) (lf 1008922871206674499) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564847) (lf 8264961094718503436332) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 7305649318299359805448) (lf 1827031) (lf 1827031)) (node (lf 3522881) (lf 17181884534) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3440975) (lf 1153051257985663012) (lf 548875)) (node (lf 1269907) (lf 702640711539064848) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 954858784151732270) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 8560172030501967134728) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9739988966106397196292) (lf 878297594512916496) (lf 9076734940747651481668) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 702645109585575960) (lf 127554490237064) (lf 127554490237064)) (node (lf 15906611397) (lf 7896161332227578953792) (lf 15906611397) (lf 15906611397)) (node (lf 1925227) (lf 8781325797102559870990) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 963877533110681628) (lf 96217938911367) (lf 96217938911367)) (node (lf 3557187603) (lf 711654508266242076) (lf 3557187603) (lf 3557187603)) (node (lf 8117540287063797563540) (lf 1044920335634071572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 7969885233938512265236) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836387863) (lf 5235040308) (lf 47830836387863) (lf 47830836387863)) (node (lf 516123) (lf 864777994169122846) (lf 516123) (lf 516123)) (node (lf 1008925627905638552) (lf 1107999867945271376) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3391773) (lf 17181376568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3473755) (lf 8560226090190170095654) (lf 1597587)) (node (lf 10551960982613777399822) (lf 6715389541134645952528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 1008901980485648430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 8781587002582412951560) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 8781587036667273412678) (lf 9597722763)) (node (lf 7315234859) (lf 774702702281457688) (lf 7315234859) (lf 7315234859)) (node (lf 100948774286038799349235726) (lf 738675560167014408) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 7231862345302922264590) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 86866653634590) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 783712101901647900) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 13288824902) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711431637323710524) (lf 9076536757075279380502) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118207768879239) (lf 105564055601216) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 8265006123018195828766) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 5460875831733246869512) (lf 1827019) (lf 1827019)) (node (lf 3211559) (lf 17181491270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3457393) (lf 7969885253729721565240) (lf 13221568645)) (node (lf 1351717) (lf 864770297587728400) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 963875879145439284) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 1153055654153191432) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 107212584845336) (lf 1153052359779008582) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 819738698689445912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206673) (lf 738675560435449868) (lf 15101206673) (lf 15101206673)) (node (lf 16577880275) (lf 8781587005880947834894) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 8264961085922410414108) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1098968479434702884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 1153040261929697302) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 116561319460936) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 8264925065921484406828) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 91268592222216) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 134155988795496) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 1153049060304551992) (lf 2617434119)) (node (lf 15503581351) (lf 79170072281104) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 7674584201973245181964) (lf 7986798663) (lf 7986798663))) (node (node (lf 17043571204103) (lf 89620667072540) (lf 9003056061838852423768) (lf 17043571204103)) (node (lf 1071961176664260750) (lf 83568118792216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 747682759824424974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 108861583835156) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 86321931657363) (lf 819750800632234030) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 6420241643651337650206) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 1044942876092203076) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 118758396592166) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 5829855753602429288464) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 7896071249239915102252) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332555800657) (lf 9002749773083725561864) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227973) (lf 1153022670682914852) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 7305793449980110340134) (lf 1138821)) (node (lf 10478164998020038606860) (lf 8264843985735028801552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681115941660810297348) (lf 819750794525327406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 9076680864566774104072) (lf 843877) (lf 843877))) (node (node (lf 9740205143287027277828) (lf 864780748316999696) (lf 8781623064364780814404) (lf 9740205143287027277828)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 1062970472298791108) (lf 123151745400904) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1071986469458493610) (lf 107761669537806) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 783713206245908618) (lf 774708756708950046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308920467) (lf 6420241642551826022428) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 882790749182656534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852466233) (lf 9002983966861419020308) (lf 7852466233) (lf 7852466233))) (node (node (lf 47832446984211) (lf 117653516083252) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 963857187447668766) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1098997066737025112) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 8707836071577133973542) (lf 1409359877)) (node (lf 999903581552459926) (lf 7822194185559232315408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117661100425350) (lf 7896161322331974303790) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925283) (lf 8560262102494514708488) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 711652308504789016) (lf 8560262136579375169606) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 774702704026288152) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644899552838074382) (lf 891797947497889800) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909421) (lf 8781388847497343172622) (lf 909421) (lf 909421))) (node (node (lf 114908697059465) (lf 954870333990141982) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 8264925057125391384604) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 15570526312) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248936159) (lf 7305739397988488773654) (lf 17248936159) (lf 17248936159))) (node (node (lf 118209782145171) (lf 105558351306816) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 1008893184392626206) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 7674485120582419595272) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 130855843250256) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 9076689898154307928120) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 963849490866274320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 117653516124212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 90169349013516) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 963853888912908312) (lf 8781623070961850581072) (lf 95117487743109)) (node (lf 7449468967) (lf 954846689523826712) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 891797947766325260) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 8781623034677966864398) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 94568939323436) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 7896071240443822080028) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 936839992360697894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 108862657576996) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 123158389325896) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575607) (lf 94563234906156) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 114358336749576) (lf 6510338127) (lf 6510338127)) (node (lf 3391803) (lf 134156257230956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 10939293748) (lf 1153055657374416952) (lf 10134560903)) (node (lf 12416508069) (lf 954842291477528592) (lf 12416508069) (lf 12416508069)) (node (lf 14027415749) (lf 1008906378532159542) (lf 14027415749) (lf 14027415749)) (node (lf 16577798375) (lf 8707691942095406694412) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 864780749122306076) (lf 1153055659521900632) (lf 25840603750411)) (node (lf 3154485265) (lf 954846689524039704) (lf 3154485265) (lf 3154485265)) (node (lf 119311307530389) (lf 936833944174329870) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 129752305074196) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525703317) (lf 95662344003630) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543157) (lf 774706002158518302) (lf 4362543157) (lf 4362543157)) (node (lf 48933972287513) (lf 140750642962500) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 134151559610406) (lf 3244301) (lf 3244301))) (node (node (lf 119307280490633) (lf 6715299469142098378768) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 963864884029227052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348688) (lf 7969741112153366380552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162439) (lf 8781532974780047196196) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 8781532975879558823974) (lf 1138823)) (node (lf 990878240020267148) (lf 7084261372214724771856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 864786790799114286) (lf 15369543813) (lf 15369543813)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 79169669586960) (lf 9003074065242245660740) (lf 84122371432581)) (node (lf 11611234443) (lf 6715326495137909162008) (lf 11611234443) (lf 11611234443)) (node (lf 1062970471896088716) (lf 963886874261880910) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 892973) (lf 127552879132686) (lf 892973) (lf 892973))) (node (node (lf 9346855575561) (lf 89620801290270) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 774704902646890524) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1044920335768289302) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 108861718052886) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 84023517546404981246148614) (lf 864791194952532022) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 819741998834958366) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 140753058881640) (lf 778323) (lf 778323)) (node (lf 3522847) (lf 135253084520516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 7305793459875714990136) (lf 2483134469)) (node (lf 303139) (lf 6715398548333900709904) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 100060390408244) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 1153040260990173192) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559941) (lf 89620398637080) (lf 9076770970644182138950) (lf 15944059559941)) (node (lf 90673421238057828838834188) (lf 783709901536215064) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523123217) (lf 1071941932593037320) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315726417) (lf 7969741115451901263886) (lf 7315726417) (lf 7315726417))) (node (node (lf 114358941237388) (lf 783720896249823267) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424633159703) (lf 85767141883932) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 16509747227) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753998954686) (lf 8707745990788493377558) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 118209782145159) (lf 963875879145463872) (lf 118209782145159) (lf 118209782145159)) (node (lf 499741) (lf 8265096195010743402526) (lf 499741) (lf 499741)) (node (lf 6510321693) (lf 6051198663690790535176) (lf 6510321693) (lf 6510321693)) (node (lf 3359023) (lf 127557845188696) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3506553) (lf 8781587028970692018232) (lf 1105927)) (node (lf 1026915284114751620) (lf 819734302253563920) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 123151745400884) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 114358605185036) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611021453) (lf 711654507528044572) (lf 8707908152260916215888) (lf 11611021453)) (node (lf 91277957943849737030778894) (lf 819738699897421848) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 1071941932861472780) (lf 14430134419) (lf 14430134419)) (node (lf 958549) (lf 1153051256509267982) (lf 958549) (lf 958549))) (node (node (lf 46731190509587) (lf 107213927071788) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 963856087936204828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 1107976778201088038) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 129753378816036) (lf 3449251) (lf 3449251))) (node (node (lf 48932092846101) (lf 123158389325902) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 134149546344456) (lf 6375989279) (lf 6375989279)) (node (lf 3375425) (lf 135255903092846) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 702640711203520528) (lf 9002902928456405270596) (lf 11208351879)) (node (lf 15637880999) (lf 8265096187314162008080) (lf 15637880999) (lf 15637880999)) (node (lf 13624713357) (lf 8265105215404137693238) (lf 13624713357) (lf 13624713357)) (node (lf 16040911047) (lf 8560181039900245147660) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 107212853280796) (lf 1153055660595642472) (lf 81604190059559036492267526)) (node (lf 385041) (lf 8265096191712208519192) (lf 385041) (lf 385041)) (node (lf 121510599237781) (lf 1098963530759962638) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781975) (lf 7305649324896429572116) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822122132367603810436) (lf 100066497314868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 8264916051025648255006) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 1071965573368102982) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 108863999754296) (lf 3244303) (lf 3244303))) (node (node (lf 972861642219094152) (lf 7822104113566684741648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1597507) (lf 1008900880974069804) (lf 1597507) (lf 1597507)) (node (lf 141302345490649) (lf 7231952413996934955016) (lf 141302345490649) (lf 141302345490649)) (node (lf 3342663) (lf 8560181053094384680996) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3539273) (lf 8707836070477622345764) (lf 90119)) (node (lf 253979) (lf 6420169578360718196752) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 864786790262145070) (lf 1614019) (lf 1614019)) (node (lf 141302345441489) (lf 7305793433487435923464) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7305658333200028598407) (lf 878296495001272336) (lf 8707800059272789360708) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 702645108243398680) (lf 15637880969) (lf 15637880969)) (node (lf 15906611409) (lf 954868679756595264) (lf 15906611409) (lf 15906611409)) (node (lf 1908841) (lf 7674512145478718750734) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387271) (lf 954848888547205148) (lf 96216999387271) (lf 96216999387271)) (node (lf 1369129474180087824) (lf 6715326497336932417564) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 121510330671253) (lf 882790749048438804) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913369) (lf 7674728321559367811092) (lf 7986913369) (lf 7986913369))) (node (node (lf 1237015) (lf 13086818356) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 7895990176750040891422) (lf 499763) (lf 499763)) (node (lf 123709622493337) (lf 972891879123910736) (lf 123709622493337) (lf 123709622493337)) (node (lf 3408153) (lf 130854232637496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3359067) (lf 8781541983078813581350) (lf 1335435)) (node (lf 10551816850382935736334) (lf 8264852992934283558928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 56630687948871) (lf 95662746697774) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 7969930263337716285448) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 963849490866135056) (lf 7969930297422576746566) (lf 1006739467)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 698139315229851656) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449927759) (lf 17181032462) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 86866250981406) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 783712100559470620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 12349300792) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 208914994790460) (lf 135249997512726) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615985504407) (lf 1008906378532012067) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295240175770) (lf 864777995108745246) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810635) (lf 7674476113383164837896) (lf 1810635) (lf 1810635)) (node (lf 3309861) (lf 129755660517446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9002893914660080746552) (lf 9463472261)) (node (lf 1368227) (lf 7895990169053459496976) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 105557948629044) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1153051256106614792) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 864780748853870616) (lf 8781713137456840015942) (lf 86321394720907)) (node (lf 1062944631225090188) (lf 7822203197156533583896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 698139315498287116) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 7969885230639977381902) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 94562496708652) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 819740898920677404) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 891802896575283236) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 8707836062781040951318) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 5235081283) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564735) (lf 783720898397323308) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 8781316786604770230280) (lf 1843421) (lf 1843421)) (node (lf 3424565) (lf 17181638744) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 9076770962947600744504) (lf 1543626759)) (node (lf 10847144912192639614982) (lf 7822284257551779889168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135164195684672269221896) (lf 864791189248278582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 135249326424076) (lf 7986864231) (lf 7986864231))) (node (node (lf 6346382602072256233604) (lf 783715955829489692) (lf 1153051260938453072) (lf 6346382602072256233604)) (node (lf 855780147877691534) (lf 864774696573861912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610133) (lf 698140415144149006) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443654372) (lf 90169885884436) (lf 16443654372) (lf 16443654372))) (node (node (lf 29139004465157) (lf 1008913530458210348) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 7896161312436369653788) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 891820488761327684) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 107763280150566) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1008922877850550356) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564831) (lf 864785691287486508) (lf 1564831) (lf 1564831)) (node (lf 14967038111) (lf 7969732104954111623176) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3457359) (lf 1153052357497307172) (lf 548883)) (node (lf 1269899) (lf 702640711941718032) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 963865983540690990) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 8707745983091911983112) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205138888510980100) (lf 89619861766160) (lf 1153035866970128452) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 702645109988229144) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14832672909) (lf 8265096213702441074752) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 1008895937198424092) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 7822131141761518780444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 1071941933398343700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986683961) (lf 8707754996888236507156) (lf 7986683961) (lf 7986683961))) (node (node (lf 47832447000599) (lf 116559171977268) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 86866250858526) (lf 417835) (lf 417835)) (node (lf 119311374647448) (lf 140751448268880) (lf 119311374647448) (lf 119311374647448)) (node (lf 3440925) (lf 108864805060676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 8707800042780114944038) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 7084324422609508073488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 954858784151945262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 9002947931467330224136) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 702645109250031640) (lf 9002947965552190685254) (lf 13624254603)) (node (lf 24741897609229) (lf 6715389545532692463640) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364581849158054887438) (lf 747682759421771784) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131407344877742) (lf 7305649321597894688782) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5435957257) (lf 107212987547678) (lf 5435957257) (lf 5435957257)) (node (lf 31339772796951) (lf 783712102304301084) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415315) (lf 13959913552) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249001711) (lf 6789149499130388987926) (lf 17249001711) (lf 17249001711))) (node (node (lf 118209782161559) (lf 105557948653632) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575901) (lf 86866653675550) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 78074452492296) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 118761215164496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 8560181064089500958776) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 79169669464080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 1008911876090232884) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 78074720927756) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537246859) (lf 83568118751256) (lf 1153055658313941062) (lf 10537246859)) (node (lf 1433647) (lf 864774695634239512) (lf 1433647) (lf 1433647)) (node (lf 15034097808) (lf 747682759690207244) (lf 15034097808) (lf 15034097808)) (node (lf 16577880243) (lf 9002947934765865107470) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 864776895194464284) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1107975678689460260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 91270471270436) (lf 3227907) (lf 3227907))) (node (node (lf 31337759301653) (lf 117653516124227) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309039) (lf 819749693805723692) (lf 4228309039) (lf 4228309039)) (node (lf 1810589) (lf 101164197019656) (lf 1810589) (lf 1810589)) (node (lf 3424567) (lf 135255500439656) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 8781713129760258621496) (lf 4764917767)) (node (lf 12282290311) (lf 954842291477479440) (lf 12282290311) (lf 12282290311)) (node (lf 5302214667) (lf 100060793208886) (lf 5302214667) (lf 5302214667)) (node (lf 7986798631) (lf 7969732107153134878732) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 85766403686428) (lf 1153049062452035672) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 954846689523990552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 828747553117241358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443539668) (lf 114359142055956) (lf 16443539668) (lf 16443539668))) (node (node (lf 117108257235091) (lf 864786796906020910) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543159) (lf 774706000816341022) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 1071964473856475204) (lf 6510288981) (lf 6510288981)) (node (lf 3457291) (lf 127554489745446) (lf 3457291) (lf 3457291))) (node (node (lf 119307280507017) (lf 6346364587667236257808) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197728441) (lf 8265006130714777223212) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 1153011673687425032) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260741) (lf 7305793448880598712356) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 7674728331454972461094) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 6346391609265000529936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 819750794927980590) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843843) (lf 1153029265873731592) (lf 843843) (lf 843843))) (node (node (lf 84122371432583) (lf 864770297789153296) (lf 9002983993249698086980) (lf 84122371432583)) (node (lf 3154485291) (lf 6346391613663047041048) (lf 3154485291) (lf 3154485291)) (node (lf 990906280788394124) (lf 963886874261880904) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 774706001822973982) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1089971177395601554) (lf 774704901304713244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 891797948437413910) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 1153055654958497812) (lf 7047159865) (lf 7047159865))) (node (node (lf 30238650327047) (lf 123156241842228) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548459) (lf 1008893184392462366) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 1071984265065775208) (lf 761939) (lf 761939)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 8781623047872106397734) (lf 2483101701)) (node (lf 999903581552459918) (lf 7895981161854204739600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126457193447558) (lf 8265096203806836424750) (lf 126457193447558) (lf 126457193447558)) (node (lf 1990851) (lf 8707836055084459556872) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 774708756306296856) (lf 8707836089169320017990) (lf 1155085)) (node (lf 7315234853) (lf 7822194189957278826520) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 936833943771676680) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 9002749776382260445198) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697043081) (lf 963857187447791646) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 819740897712701468) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 15838961772) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248936127) (lf 7969822184643240591382) (lf 17248936127) (lf 17248936127))) (node (node (lf 100615985488007) (lf 954868679756480547) (lf 100615985488007) (lf 100615985488007)) (node (lf 499765) (lf 954849988058923038) (lf 499765) (lf 499765)) (node (lf 999920077649821850) (lf 7969633025762309292040) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3162411) (lf 134154378182736) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 1153030368606601272) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 1008885487811067920) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 123151745351732) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 101164465455116) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731940485) (lf 1008889885857701912) (lf 9002983999846767853648) (lf 9731940485)) (node (lf 7449468943) (lf 963853888912785432) (lf 7449468943) (lf 7449468943)) (node (lf 16309199059) (lf 936833944040112140) (lf 16309199059) (lf 16309199059)) (node (lf 958579) (lf 9002983963562884136974) (lf 958579) (lf 958579))) (node (node (lf 15944596496403) (lf 94562832375852) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 8265006121918684200988) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1044926383417786406) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 114360215797796) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846103) (lf 116553870327875) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575599) (lf 954857684640104492) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 118756383326216) (lf 6510338079) (lf 6510338079)) (node (lf 3473723) (lf 135255768875116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208302727) (lf 734170311808974864) (lf 7674737355146901635140) (lf 11208302727)) (node (lf 11208532105) (lf 963849490866487312) (lf 11208532105) (lf 11208532105)) (node (lf 15906513099) (lf 963870381587415094) (lf 15906513099) (lf 15906513099)) (node (lf 15638257863) (lf 7969876222341210996748) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 864776894858919964) (lf 8781713156148537688168) (lf 43432789794827)) (node (lf 385069) (lf 963853888912998424) (lf 385069) (lf 385069)) (node (lf 134704470319301) (lf 972862741193359374) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 134150351650836) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 95668451000366) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 774706002561171486) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 936857584546742342) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 135251071254566) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007061) (lf 7084234350616960499728) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922748) (lf 1008900880974020652) (lf 140750441922748) (lf 140750441922748)) (node (lf 1585320401457315920) (lf 8707610875103090622472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211591) (lf 9002893903664964468772) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1153029267886997542) (lf 1204359)) (node (lf 990895282651873428) (lf 711647910793822224) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276495052932) (lf 864786791201767470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 8707754990291166740488) (lf 1892581) (lf 1892581))) (node (node (lf 9731907717) (lf 107212047974416) (lf 1153051260133146692) (lf 9731907717)) (node (lf 15772000427) (lf 7084261376612771282968) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472298741900) (lf 1008923970718318670) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15906726061) (lf 129751902421006) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973581) (lf 86865915314206) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 774704903049543708) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1071941933532561430) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338057388088) (lf 114359276273686) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 87421443301523) (lf 864791188510081078) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 7822239229252087496734) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 1099009161364930670) (lf 680011) (lf 680011)) (node (lf 3178789) (lf 17181474884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 7674728341350577111096) (lf 4630618117)) (node (lf 319523) (lf 7084333429808762830864) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 100060793061428) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 9003056017858387312648) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 83567380430872) (lf 1153040265150922822) (lf 24740957921293)) (node (lf 130304812884133) (lf 6715398552731947221016) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223439) (lf 1098963530357309448) (lf 6510223439) (lf 6510223439)) (node (lf 893033) (lf 7969822180245194080270) (lf 893033) (lf 893033))) (node (node (lf 114358941237384) (lf 783720904101576748) (lf 114358941237384) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 954848888547082268) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 16510050422) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753462083774) (lf 8707754997987748134934) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 6715326495144419672198) (lf 1008911880586788928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 8265105202209998159902) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 6124985639985762959368) (lf 761941) (lf 761941)) (node (lf 3244337) (lf 129756868477016) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 9002947957855609290808) (lf 1006706695)) (node (lf 1368103) (lf 7896026197850478526480) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 963886874261880884) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 118756651761676) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 878288799225069596) (lf 8781695128555888640080) (lf 95118293049477)) (node (lf 96218744414351) (lf 819738700300075032) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1098963530625744908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 958517) (lf 9076870019049658892302) (lf 958517) (lf 958517))) (node (node (lf 15944596496389) (lf 954857684640227372) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076626847213796245654) (lf 1008892084880998428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 140748629696550) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846089) (lf 963886879429279828) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819292319) (lf 819749695013699628) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 135249057988616) (lf 15101321431) (lf 15101321431)) (node (lf 3408193) (lf 17181818990) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 711647910458277904) (lf 9076689904751377694788) (lf 13355835527)) (node (lf 15637733513) (lf 8265105194513416765456) (lf 15637733513) (lf 15637733513)) (node (lf 15906463885) (lf 105558351347776) (lf 15906463885) (lf 15906463885)) (node (lf 16040911015) (lf 8707836057283482812428) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723237347941498886) (lf 89620667285532) (lf 1153052362329145452) (lf 81605370723237347941498886)) (node (lf 4362444817) (lf 8265105198911463276568) (lf 4362444817) (lf 4362444817)) (node (lf 134704738771141) (lf 1107970730014720014) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781943) (lf 8707601874500905631764) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848893111279762) (lf 105557411659811) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416639129) (lf 783713200071098398) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 1098987168514752539) (lf 5973286937) (lf 5973286937)) (node (lf 3178773) (lf 114361557975096) (lf 3178773) (lf 3178773))) (node (node (lf 972878684850667668) (lf 7895891089861657165840) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 7896161321232462676012) (lf 565315) (lf 565315)) (node (lf 141302345490641) (lf 7305739390291907379208) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375433) (lf 8707755005684329529380) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 548871) (lf 3359055) (lf 1153040262869221412) (lf 548871)) (node (lf 1286299) (lf 702640710196887568) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 95662343880750) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 7674728314962298044424) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1122313) (lf 783715955024183312) (lf 8781587035567761784900) (lf 1122313)) (node (lf 101166211170440) (lf 6715317487938654404632) (lf 101166211170440) (lf 101166211170440)) (node (lf 14832771213) (lf 963875879145553984) (lf 14832771213) (lf 14832771213)) (node (lf 860233) (lf 6051207674188580175886) (lf 860233) (lf 860233))) (node (node (lf 96217938927759) (lf 963859940924637212) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 7084261378811794538524) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 891797948303196180) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913337) (lf 8707745989688981749780) (lf 7986913337) (lf 7986913337))) (node (node (lf 17044108140563) (lf 5234917411) (lf 17044108140563) (lf 17044108140563)) (node (lf 499739) (lf 8264925058224903012382) (lf 499739) (lf 499739)) (node (lf 123159866687700) (lf 1044949473161969744) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424537) (lf 134152767569976) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1153030367398641702) (lf 1597579)) (node (lf 10551960965571011592206) (lf 6420241635954756255760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 47834057990151) (lf 954858784151896110) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 8560226073697495678984) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 963849490866397200) (lf 8560226107782356140102) (lf 2885787659)) (node (lf 3020251173) (lf 8264852997332330070040) (lf 3020251173) (lf 3020251173)) (node (lf 61028197523471) (lf 698140414741495816) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 6125057700878335901710) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 107212987498526) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 6715398554930970476572) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215052822) (lf 13153894427) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 208914994659388) (lf 17181098006) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118208171548823) (lf 1008906383028650038) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 7822284265248361283614) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 8559919828922833928200) (lf 1810587) (lf 1810587)) (node (lf 3326245) (lf 134153707094086) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 1153029269094957112) (lf 10000343173)) (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 105558351282228) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9003083039456151584776) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 864774695835664408) (lf 9003074066341757288518) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 7895990173451506008088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436416017) (lf 698140415009931276) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 7969930266636251168782) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 107213926858796) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 819740899323330588) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1044925283906158628) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 8781623039076013375510) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 13086867528) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 7822203208151649861676) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 8707538817509052563464) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 129757942218856) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 8707908139066776682552) (lf 2617368583)) (node (lf 12282355879) (lf 7896071233846752313360) (lf 12282355879) (lf 12282355879)) (node (lf 99135754527527676485877768) (lf 7822284278442500816950) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 6789140486433576091660) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 783712101566103580) (lf 9076870055333542608976) (lf 1171471)) (node (lf 1071961176664260774) (lf 7896071238244798824472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 10403037198) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654356) (lf 101165002326036) (lf 16443654356) (lf 16443654356))) (node (node (lf 46732801187861) (lf 95661001654307) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813337) (lf 8265096193911231774748) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 936856485035114564) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 108862791794726) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 1008923970718318659) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 864785691690139692) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 8707601867903835865096) (lf 1826975) (lf 1826975)) (node (lf 3178821) (lf 7231952429390097743908) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 1153055656032239652) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 7822122127965194256400) (lf 1286173) (lf 1286173)) (node (lf 11953940565910847266882) (lf 1008901980485484590) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1153045214564909264) (lf 8781532959386884407304) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9740205143286557491204) (lf 79169333919760) (lf 8560262135479863541828) (lf 9740205143286557491204)) (node (lf 127555698213000) (lf 7822122132363240767512) (lf 127555698213000) (lf 127555698213000)) (node (lf 15906414733) (lf 8265105220901695832128) (lf 15906414733) (lf 15906414733)) (node (lf 16040943819) (lf 91268994875406) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 1008892084880957468) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 7895918118056491204636) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 10403102742) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597337) (lf 8707800032884510294036) (lf 7852597337) (lf 7852597337))) (node (node (lf 30238650327059) (lf 116553870237748) (lf 30238650327059) (lf 30238650327059)) (node (lf 11584834534455200006170) (lf 86866653511710) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123159866687640) (lf 1044953871208480856) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490077) (lf 114362363281476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3539291) (lf 8781587019075087368230) (lf 1089541)) (node (lf 855771350710796430) (lf 774698305577123856) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821735768159698950) (lf 963865983540903982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 9076734907762302648328) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 878287699444989976) (lf 9076734941847163109446) (lf 11476787339)) (node (lf 59926403964965) (lf 7084324427007554584600) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 828747552714588168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976937) (lf 7969732108252646506510) (lf 7449976937) (lf 7449976937))) (node (node (lf 79724190736521) (lf 954852741804097566) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 7822203199355556839452) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 14496235547) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001695) (lf 7674593214670058078230) (lf 17249001695) (lf 17249001695))) (node (node (lf 100615985488019) (lf 107215269199936) (lf 100615985488019) (lf 100615985488019)) (node (lf 532541) (lf 954849988058873886) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 6051171642093026263048) (lf 1728715) (lf 1728715)) (node (lf 3260711) (lf 127557308317776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 8707755016679445807160) (lf 11074117765)) (node (lf 10773348927599370608674) (lf 79170072117264) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852101) (lf 5235081268) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 6051171644292049518604) (lf 15638241477) (lf 15638241477))) (node (node (lf 11610988683) (lf 954852741401444376) (lf 8560262142076933308496) (lf 11610988683)) (node (lf 3154468879) (lf 83567715975192) (lf 3154468879) (lf 3154468879)) (node (lf 1728595) (lf 828747552983023628) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8560262105793049591822) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 864785690951942188) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 864776895597117468) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 882796796832153638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3252619) (lf 101166076067876) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 117660831105096) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309023) (lf 864785690750517292) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 17181769832) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 1153051259327840312) (lf 4765048839)) (node (lf 100617059360903) (lf 963849490866438160) (lf 100617059360903) (lf 100617059360903)) (node (lf 1925323) (lf 954863182198407222) (lf 1925323) (lf 1925323)) (node (lf 6912794663) (lf 9002749775282748817420) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789811215) (lf 819744752848519196) (lf 9003074076237361938520) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 963853888912949272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 882790748645785614) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 118757188632596) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 95662343831587) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655833) (lf 6715389548831227346974) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 1098986071620747332) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 129753513033766) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 6420151563962208682000) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115624304824) (lf 94563235069996) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 7231871349203642138632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293509) (lf 7969876235535350530084) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 7969876236634862157862) (lf 1335429)) (node (lf 103914386137229) (lf 6420178585559972954128) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369674949) (lf 7896026214343152943150) (lf 15369674949) (lf 15369674949)) (node (lf 876611) (lf 7674737322161552801800) (lf 876611) (lf 876611))) (node (node (lf 9731907719) (lf 79169669324816) (lf 1153040265016705092) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 6420178589958019465240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963874826322060) (lf 1008922871206674504) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 893035) (lf 114358739402766) (lf 893035) (lf 893035))) (node (node (lf 783713206178758790) (lf 878296495940796446) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412501) (lf 6715389547731715719196) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 936833944711200790) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825560) (lf 90170020102166) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 47830836371463) (lf 123151745310772) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548443) (lf 7084369466302363254814) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1099005862830047336) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 130855037943876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 9002983976757023670310) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 8264916043329066860560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575395639430) (lf 8265105211006091182126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 8781623031379431981064) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559947) (lf 783709901133471768) (lf 8781623065464292442182) (lf 15944059559947)) (node (lf 7315234829) (lf 7895981166252251250712) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 972862740790706184) (lf 53331750412361) (lf 53331750412361)) (node (lf 909417) (lf 9076536752677232869390) (lf 909417) (lf 909417))) (node (node (lf 79724123619464) (lf 1008895937332641822) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633258007) (lf 864776894657495068) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 15973179502) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999085790) (lf 9076626829067826954262) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 118208171532423) (lf 954868685058244672) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094009373) (lf 963857187447881758) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 8707502788712033533960) (lf 6510321749) (lf 6510321749)) (node (lf 3260715) (lf 135253889826896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 8560226100085774745656) (lf 13221798021)) (node (lf 11611185285) (lf 7084369458605781860368) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 116553870327860) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 107761535320076) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 1008913529116033048) (lf 9076770976141740277840) (lf 95118293082253)) (node (lf 25841409253391) (lf 1008889885857579032) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916691) (lf 972862741059141644) (lf 14295916691) (lf 14295916691)) (node (lf 7852679253) (lf 9076770939857856561166) (lf 7852679253) (lf 7852679253))) (node (node (lf 29138736029715) (lf 107213927022636) (lf 29138736029715) (lf 29138736029715)) (node (lf 7010591510958326464662) (lf 85767142047772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1071947981182058534) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 118758262374436) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 117653516173379) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575583) (lf 963864884029063212) (lf 12953575583) (lf 12953575583)) (node (lf 6376054863) (lf 127552476479496) (lf 6376054863) (lf 6376054863)) (node (lf 3522875) (lf 17181802604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355786375) (lf 684626312694005776) (lf 7969885260326791331908) (lf 13355786375)) (node (lf 15637733541) (lf 1008885487811280912) (lf 15637733541) (lf 15637733541)) (node (lf 14027415693) (lf 1008906378532208694) (lf 14027415693) (lf 14027415693)) (node (lf 15638257831) (lf 8560172032700990390284) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 89620667236380) (lf 9003074085033454960744) (lf 43432789794823)) (node (lf 4362461201) (lf 1008889885857792024) (lf 4362461201) (lf 4362461201)) (node (lf 117112149942421) (lf 1044920335231418382) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 135249863294996) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 1008901980485435427) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543129) (lf 7822194193255813709854) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 972886381565771846) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 17181229094) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007049) (lf 684626313029550096) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922744) (lf 954857684640317484) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401323098192) (lf 9002758780282980319240) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227975) (lf 1153029267752779812) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 7674737338654227218470) (lf 1335431)) (node (lf 990895282651873420) (lf 711647911196475408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 7822284274044454305838) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349))) (node (node (lf 10268778629) (lf 79170072240144) (lf 9003083072441500418116) (lf 10268778629)) (node (lf 11745452171) (lf 711652308840333336) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 8265105231896812109908) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676909) (lf 130851414065166) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898509) (lf 819744752982736926) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 140747891458070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693417238545760312) (lf 118757322850326) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 100615582834835) (lf 100060793167926) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 7896026205547059920926) (lf 1466539) (lf 1466539)) (node (lf 12765570287955020955674) (lf 1108016360619688046) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195173) (lf 114362497499206) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 8560172056890246201400) (lf 2483200005)) (node (lf 352291) (lf 783705504831881232) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 954863182198259764) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1153049057083326472) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888517) (lf 107212584681496) (lf 8707908146763358076998) (lf 24740957888517)) (node (lf 130303739076749) (lf 7084333434206809341976) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 1107970729612066824) (lf 53331750412305) (lf 53331750412305)) (node (lf 893009) (lf 1153022669206519822) (lf 893009) (lf 893009))) (node (node (lf 114358941221000) (lf 878297596391964716) (lf 114358941221000) (lf 114358941221000)) (node (lf 93696104730989123407855654) (lf 963856087936040988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 2097307) (lf 135804116164759) (lf 135804116164759)) (node (lf 135255903944894) (lf 7969930271034297679894) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 7895918115861830975622) (lf 1008911876090257472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559197) (lf 783720896652492844) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 7305577260705321746440) (lf 6241820701) (lf 6241820701)) (node (lf 3162419) (lf 130856380121176) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 8560262128882793775160) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 8264961079325340647440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 1008922871206674484) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 127552744914956) (lf 1892455) (lf 1892455))) (node (node (lf 10537246853) (lf 774708756574732316) (lf 9003056057440805912656) (lf 10537246853)) (node (lf 131403384971431) (lf 7896026202248525037592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 1107970729880502284) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 82473304375316) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 954870334929666092) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 954848888547295260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 882806692436803640) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 135250937036836) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028832560988180) (lf 963886874261880899) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564855) (lf 7822239236948668891180) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 17180983304) (lf 1843423) (lf 1843423)) (node (lf 3440961) (lf 135256305746036) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 878288798419763216) (lf 1153030369411907652) (lf 11208417415)) (node (lf 12416491657) (lf 5829873772398985314328) (lf 12416491657) (lf 12416491657)) (node (lf 14832771269) (lf 954868679756546112) (lf 14832771269) (lf 14832771269)) (node (lf 16577781959) (lf 1153049057351761932) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 85767142006812) (lf 1153055660864077932) (lf 87420906365067)) (node (lf 532525) (lf 6346391615862070296604) (lf 532525) (lf 532525)) (node (lf 119311307415701) (lf 140747891392526) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 7674593213570546450452) (lf 16577650871) (lf 16577650871))) (node (node (lf 954846693886673028) (lf 105564055535668) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526425) (lf 7084333437505344225310) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509781) (lf 1098987171132375110) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277077) (lf 118759604551736) (lf 3277077) (lf 3277077))) (node (node (lf 972878684850667656) (lf 8264825971336519286800) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 7674674271766769500168) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408201) (lf 8781541981979301953572) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p36375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb4285922986fe05e2911cd3d1a621c2469952218ca61a8491086290d92488c2e486eca44f0ff431e8451082148968d987a0a4471cd439986090e860ef435682990749488632986e48d8f194c23c848b0e6616d436384f50dc5487e36385b4a43b1c2c3888fb70d8a3ed290dc3190c7e00fc1295219a43204ac08e8e96a43339340928e5aa42f069c2f28236a42b179c1f2873ca26f0f7489b52138bc61bfc39d5211840a0f3c0c48228a41f08141e880f90455483641d883d0fc108ce1048232a413177c904520b8b6e15ac2f652098e820f6439e47878bb208140c582270e97148c1fcd1a50f2d060e10185f109ca08420bec17d002a060a1fbc3f907220fda3a4c00f0e961d2221cc0810871151e42b87868873101c2a3867f0871481e1f1873ea40b18fc12851eb880e47aa901c3df0e71140e27a85030b69480618883a4a3ff172424c51fd80aa05fa8fdc023037d47e60a281c28867101c21951f7880a090c02b802ca3eb134c2da51f399f216d23f7c8310fdd47c6430879ea3df1b1438044338a6e10ca8f6c67523bd47ae29b8436a3d3014c0bf51e78a6a1c028f2c7570f4d478e01680b3841a02ca8d3c0b1021d1e4e8d38792a3c3101c21951df880e10d28eec67b0d060b9a8ebc40723ad1d863cd85f30ec220fa8edc5d50bb62fea8e6d1cd0f254766255875d0f3109c6138867d0d021cfa8ebc683086947561228270a3a7052c0de51118b8e44428e8c3c10439473e2e985bb095617cc403c807239b21c441951cb82ee05bc01651c982da05d401651c78c5e1b928e2c29905d508762e5821ca387172428551c1880e10e28dfd1a90be546f61bf917ca377101c3418438a347081c8d151b9848a1a0c13851b7877e0fd28dac4d30a2146ce4278772a343081c8d051b190e2201a3f6c1690fda1dfe423877ea35f1b1437151ad8b8a12523e3c7610f8d46ae43087e8903321c440c480d8f1620d23aec75d101946a688f8834a34f21c44314821907a20828d2c75b1039468e2e691a1877e087a8cfc7ef10621e928a6c3bd2299444e2e69112a33b1f1442b878ca3370824106810ea2530c0c89451998dba0ed439351978d1a1a828cac7c510ae21a28c9cfc70d663f228c8c29905cd463e3398688a31b0a6434f82590585462e32686e50c521a228c4d1890e1e1c447bf51899f021c4c7dd51879f0e3f0438a8fcaa30b0b041d2824b060e0c8a8c1d10f10d9460605a86952299212e3ae884aa2b30edc8ac517fa23e45ca8bec3bd07dd45ce1d99172a2f70dfc1f7517581be087a8b6c24704920e928a6c299058d45263d4885f0fcd44ae38387051efd1d7e23885b4822b045426586050bfa17143a0912b229a1d7c8a4917522d945e638287031f7545de03c810e8ec71d8c3e48340a2eb0eb41b9830314b2170436e914f878e453a8b9c5c10dba1c9a8b8c3c7227545be8a283e8a2db0c0c2658a4ca2d71f743c5c8670f1545263af914922ad1ed63a387b5052d45a637786a30e7d459e0858234a2cb053411947c390ce1f0a44cc409081616d23c7c89d113200b23afd14d14c231f43c7875ea2c30c2419251558ab61344276478f81ce03bc8918ba28ebf318c8aa8ba322c2082411a8109046601e44d789ab22262d3410183bb0b8245943b1881922ce21b43af878f0422084c0a980b522d631fc8b4802d029a16d4239850aa2d706140b08ae3034e320437a855b0bae134429151698832144c28585af0d8e126c34f86e4a2cf1c9c36e8c44a2cb17041dd8203135e26ac3c4886304221c9c0a986d30db631fc286851309ae458e20c802ca2ab08142ed83cf04561e4c3b18863188a1b741da87250e4e1a6c2e08be522262d328a6d14d14c231f48aa8ba314c203bc2ed820522c62f948898b4d188a0eec2e086dd0e4e218c43687630ebe1e4c3c78227042206140a9815f15c60df40fe5163860229828aad15522c30c045f25155a26e2b8c1048233037232042b48235021226bc0d789ab036a00b488980e1169a311472e815f1dde049c0238dd4a29b45348a3915506e6457e1818a4ca2bb0c0c4fb515b8e4e054c369850ca2b3170434d8728a2af0c0c5055155a2260ebc1818a0b143a29342e091538796454636e914f87d24514393514d841208cc89b8185037245241818a0b13ee29bc1d785c106ee15a452686dd02be1c9c0ef886510ce1e128a5c2030b8208428a4d113228f0bfc1818a2ea28b447c3ee51438b26165a8a0c37706e62b3a89fca6b01f2287289ec17f043544ee1848340a2730df40ff51358b821c9a895d12b226a0c0c60d513784120694119513585f644aa899c64d0d1144c632c841ca25f1e74896c85f0f5144ae530912985f228fa08ac4cb022a29ac1f283e30e6a28740898a3f01f244a208ac303022944a63538e9e822b1d041f283e30e6a31f45d18c1b01de1a9c74f81138226006c08a47e38ec21f8a420c7471082186a893c099035207fa3ddc8710f7544960a2802ca247082411a512189a6143288fc86710c94476038810ea2371f6c88cc8710f25445e05a82c6a22b0fbc1c983588b2f165c2575113840e038c888c3c1043d443e3af878ea21b12f4885c5d30be508761038173043944263178627041208cc0d381a50e01441e103821ca20b080c2dd83ad0421440e10285d5079608a22fbc46f092517d62fb85930be9) (ReplayFast.packedGroup 6 0x45f2219c081086547ae04091eaa223081c888415184160542151c2470545086610382188437081c10d4221840e088212dc24304b50c56124831489bb102c26e4231841208c211bc209046d08be104822ea26b0eec89a521387be484a8dcc08323714bc61cf839b06b14bbe26985488597067401642c5858a0e5416552ed82a607f2975c67f23bd4a36020928ca5d301dc973c67b23bd4b96203853506bd4b8e2f0858e8f671f643d952e188e2126296fc013022149de2e69276a4fb19fc93e481190ce2042946c3fd0c7a4a3296cc3ff25b14b7604191ba8a0b05242da44f78a0a13da16cc23d05b2098a209c3fd0825099611e8264a5b7046c04651af8ca646ba96cc51908594a4e11e9292903b167c40e885710514b5e331929ea5ab01f48e04541a486022a29dc5410a7521163d9861b0fb22112959c08125654b4e27985b4a5a319d4344478380d61e0a967c5c90a194b3633a8435880e01dc21a477790be1dda952c64f25494b2e2ef860ca54b13fc95252c98cee1a223e8c8710fa20e3a963c67524f54a7e11e929ea58b199c253842aa58718bc35652c1865e4a8a95fc1f3257b011c05145138a021642287c50f0b46144a95dc31d13e11076202841c8fef03f43bd87f6a573172c10d461f8c3e1ab295bc39505c94ad61e9835707260fba3c0c85f0f01024e11e8092a56719d48f552b189ae16d2957c62b0c5a00b2956c2cd02214aae1ff833b25124a8c94ad2950ff11236246847b0b6914ee29d85b48cd714e40e1435380c619aa1a7c34f06a60e92928c23d00c2024e336925081230f8c1d240018122000404952a98d1a1ab28fcc1e723f14a9620292a4a4771e2c3ca47e9a4761fa2953c23d0cda0cec13252a580aa1072951c23d0cde0992950c3e50bce1cea94fc2d104c519ae1ff866b0a2e10b294ec3e52537179c119529989fe05ea94bd1ab0fe94a5641887b08a6716ac249452f8a6614bc2da529385a6098a2a8c6a10c5e1b8a2a7c54f0b5215428ebc08323ad4a462c0928f89a61532946c4e308254a2e32c84fd10a944c620291308f5f0cec3d74e6b806a00c473552898cd614742164769811e10de418876886bf19fc03b843686bb0d741cc835ea43708ec90d47af847a1eba427c7ad0ef7213c3bd5287802a00440de4847802206fa3d7c66300d60992218c40708611e0e11e8143039a0cbc132819b0f5e211c3c1528580fa10d2941c5c30bba1822940c1a70bca153293fc1730b96143293ec535086149ee3278688a4f30ebc1dc8bce838b0f7c39d41c1838a00740e04ef99fc23d8418f8ef88ddb05140bc46e78dda188437352778046033489e47b9909a1ee293ac65d04b513de27b85b4a4e702ac07252718d8a1b92937c6c50cb21b9211ac3970722178411a526d8b8a49ae2ef8608a4d30f6c1ab52678c6e00b2547c4c1151d499682b905b0d5e4162547c0f10d4e3b2a15cc56d151d094611d803b05720942931c14502fd459610491650b6949860b7925aa4bf0f548e2525d877a18461ec83f48c1f18442d0860e8faf0e3c3f287d68f9b215c3e6525b8b96441a10fc207043d49662f08608a4af135436852558156043a929c247053600b2911c063244549461988264a49f007c31c524d8cde10ae1ff842aa4970ffc037842ca49301840378e1ea48f07bc0df5245848a19f431c5243a25a1d920a6c14d0a5e13720a3c14702f1490613f82c0a47f1b7436d8a50a47b02343cfc79f247721843b347bd909e1ef2919c4ef0b6948ae0958e62a4470ffc21587f3811a1fcc42f8764a4430074011810ea43b0a641724e9189d221a4409c85710252156202804b08391ea631c86cb0b691b1e2f48742857b0af439686c70ca61bb427e918b24451d1e1b7837718c512461b78f88857b194c24887470d420af414c86ad0c521b9212ac23b233e09523d3c8350be11dce1e483e88eb721a438d87598eb621523abc3af0e4910461fe84108e9f217c3f947478b4e16cc24a42bd89221cd439687332442194c35082a50d2a0af41608759077a046409f813b0dca1bb43a180710c5218d42bf843723161ab416682e31d221d1c3608e5a8e8f1d3c01d863f04761d1c1288f691eca1e9c91387570fe11d3e3608f548e8f198c11e863f007609443ce87a10e8e1d3c3d4877304c6001600280c29d23397c7d18f6d1eb23e4c7e6823d0cda01bc01d864904a244bc13148658476094215ec653057a0e943c2c6c90dc91d662aa86d305820e4c1d383bd0dca1bb43a186290c6a137c28085850afe462c35684312466004400a802f00b21d64144826705c6070c11b86290c6a10c43c29219243a3c849158ef08f0b3a447be8f811ef60494251844514d51d6604382cd06c60e0413c832b06c206143ac8fa31eda3d647c98fcd07fe08f4336806f0c9210548a482648eb348f491d81e30f0a1d644328724a47b48f4360866107fe3e3c7b4863d082a08f48a48260a47b3e7c0958e58a4771a1c4fb5233a4660e04133828b06c248e603980a2a4670a24148826901454876360921ca457073491944918e664884329847d092248ac2da921f09e21b8a91bc2e50d5948d6344828aa46727f44f9819913d548c613486aca45f0ed4392522ba45648b63388688a45734b43608d32a443194c35091130e661cd4910820b072e169c2d885b30c1212543a180e107de)) (q (ReplayFast.packedGroup 6 0x9f49864783818227047438f5501fa217c52d8e6926324a94741928b1d6a3ab433782851d52073418e878308422b4252dd30d1d624c2c1af928b1d6e1c0c75a49c19eaa03047a68f2b01fa217c09292ff1e2e0a14727928b254a3d3c7728f5d039a4aea42fcf551e9a4a3207ec0fd1d191de613e928881fb3d3407e877926063d523bcc7791ea9215e1df91068ff70f5c11740fd9eaa3aac07e80451eaa1fec42b930d1d5a193c221841d1d5e16140f981f725163a0c7548eb5063a21c489e885e90e3193c916485780ee215c97147fb9e9a1fec0f9928d1ea91fee7a680fd008a3d543fd81f725163cac327841d0b0a3d4c7728f4f1eba128c18e885f98b613140508a4e909f293c1b98a628ff73d340608f5503fa0a1442f40fd81fa3a323aac5cd043503f67298f550182213c43881f31d563fec7a68f511e2e029401e92c107fa019464889c1138629ac4e3809b012a296c5d681911ea61d143aa87e70ff603f2755cf4d1c9f3d4c21d8f5090e3213c0608f5510e23fc47278eab1d0e3abc8f18ead00da146498d8eb11eaa21c497e531b807a19849139297a52e10b28f1c07710ae478c75853178a16400e2d784949fe33d5c7aa8ff11cd2213c43880c120063c5a984c5e704614c162d586089fe33d347aa884f10e2030478b88671fe23d5a801cf531fe3128c28c8c9090e321c403b88571fe23fbc2289002909f213c74652fd9d5e03047438e691d5a14647aa8ffb027629ba8f1c35f0e123ada427c84f1eaa3d348f181f303ee4a2c7a984a3189e4bf47a74a5b846216a452d52fd9dca0c747ae51e39e9a3d5442780c11ea6128c64891e31ea54aae0a18039014a1d228f1cf570a323c5a7f2c50722613d3603b91e0909f213c7464e6980ee215a427c0991e5609f479588570c9e03047f281f303ee4a2c9168f551ff604ec8c7884e94b708bc1188399073616ac0a891e2909f0d747a78f4d1cd2213c2518a5a9fcb4aac7954efb87ba08ba734ce691df63ffc800811f094a3f92955cf5510ae4a32795cf551e5601dc95552e39d624c240fb928b1d521c4475a524d88e202ca7f6cd450b693f9618e8a4e9e574bf47aa484f865e0cc479540fd8822184c21540c180e64c1400a931703860cac0df82230182215c0228f5504fa03f442784a31d19213e7568e691fca049442740fd818209f4982809d00e6005498b81c306564b8c42b8047008a3d5407e924d1fda3a9a07ecead1cd2047c07e5317a5c601cc0608857260a011498b8f54a5c701cc0608857260a012c00a8f5510e207b40df81c307ba4b8c891484f814a019c168884ea6333ab421d8eaaa62f026c7fd8a6b1d1a4b062518f529ff73a3408f8e5281833d5494493171eaa01cc982804b008a027c960809d008e03042518fed824a29aa060c02f1ff639a47f68efb023e029491389f70fd646cc060815f14994c5e03991e0a58347849608ffb08a23fb27f8c45b089e3fc298ac7db07d14c4e88c8228a5af019c96b53118cc6098a987c67b23814c3675884451d594c2e75884511d554c26757845b1d614c160398f5523c21de498281ed25fe028a926d24d252a4a8a97fcf551d1a3d4c09d84a325fe10ec7a8848f0d7e3d6a982d3051ea94c1e3258688909f03ec427825ea60b1de403991e11d1a4a34981cf532603128c97fc27d0f654bf68f092aaa583111421d8ff08f673a347a98f4d00d219bc168877b8f6649323bcc6c11eb105061ed835881fb3ab47f28efb1cd208f416880670072029407e87790ef61eb412f8263065618540e181410e914aae7ac84451ea54a367ab84431ea54a263608eb0a40b03140165189a5f219bc16887b2a30f447c8ac51758bc2448a8b8c74107ed459e2e3821aa27b128c2508eb290bf217c7fc844520051ece3fd87b304c521c64388ff908763fba438c44f08863fb2433c6c11ff521863bf800e90bf116c2218ffa90af19d48e041838b76060a426c20722790af634682bc84e309141384843a312461a41ec05d25ad20ee030929e906301bc955482f87fe4a22416c06f258120ae11d92048423080c1084225840a0892115c205045520a62e69174849f08ec127424d84760932129c23b04a5084e1018212842b080c10a440f87fa103a20ac3fd0829209e1b29170845b08141164229840a08a2113c205044d097e11e825e885b0ffc2164263847a098a130c23d04c120961f0916688530ffc214442f87fe10ba3f2c45525191f3e3f287ce8f371f943cd47918fca1e423dbc83d0f6d1f6641e883a8eab1f643aa476b8fb21daa3a9c8310ea51fe641887f88eeb20c43ba40a9909a02a2401c84d1005200642b88008f8b215c3e2476d90ce1db23a8c8670ea11efe43887be8f9321c43e4477190c21dc2186c85f06191d1642f87448c37210c30d459f905e167a3eac8290b3d1f4e415859e8f7f20942cf47b7905a167a3b6c8270b3d0e3e3ea838e8ea31f4c1c7430d8f7e0c3214bc7b7052d02a63b680a8801f1d44007474d8e9a003a3a2c745001d1d4e3a9800e8eab1d5400745518ca6154297dc62f0d414be6337806f094610aa95cc20725714bde33d8430a58b01a496252f58b8e4962941c57f25054a8e03792a286bf101c1af435388960d4a942c407250949d6121927484a3190c128414d88160532926c06f2499485e1049216a41f176c90752f387aa) (q (ReplayFast.packedGroup 6 0x8241718116a8ab1754a085453a89a04daa28c6b31a6d513ea2782d505a2355aa27c5b30b5a169c2d88ceb05a647caa26c20d0412045aa25cd4f05a233ba91bc3a3073a48daa24c20d0412045c8cd82cd02324aeaa23d243011951161d6944387960fa2a20c133233550fe202849a927f082c106893f127a00b2a1ec18b044d50ee133837d051d50e63e687dea86f1a3c2da5435848e091417254338b9602c42da54318b764da2a17c1b1036e00b2a16c54f0aa6134c2c8542b880a1024249542987ba17940dc82328dd318a430e86e8a84f17940d38230a84b12aca11c75d103d50862f281a70465507e1ee81b5045d50762dd940d101a17c2a0dc4bf0ba650662dd940d101a17caa0bc0ef097e08aca0ad1cd0be9504e2d785ab0a995046115940fa39a17c29f8c58127e150361db80bd0425502e2668496a107420c7138441214d502621d84531bf9501e136835ca80b025c09e54038a5a16d29c8c395072209a49c8540180fa154a9ffc65b04b50bb62f1873a85d30bb41cd82e8a7fb05cc95c53fb89a21efa9fcc26706b94fde9d48728a7af1bfc9eb53f586e60db461d53f38dde1cea9f8c1730a154fbe13392f1a5e20b9a9f6c65104b54fae1f1873ca7d3447c9ae53e781b2086a9f2c13105d54f8e2ee85830c114f863e487c0a7bf16e48cc53dd82d6054626d8150a7b70efc9ecc3d522f54e7625e8a6a87e7171c1df910707b21d042ef939d07e54ef69de8868a7af06b41ad534f8b0a4d3a9eac5df0c154f4e25e8b56a7a31f14191414982924f3e36584dca79b1d6c89a52cb8e824b2a9e5d19506454d2e2e1934aa4b70efc92d53c984ce0b9a9e3c39507220e4c13382e70e5a0d629e2c30906d20c8a9e1c0d923454f061c682a706454efe2ef873ea77b204c276426f84de49a2753c3d31d4d4eee437935ca7731b749cd53b786f20fba9dac30906d24e129d9c3bd01a70f641f740c781a6031a9d8c29907c60baa063c0c700594ebe0508200a75b11c424c84952757195420e53a98f6e21b240bc6f5104d1f1e3e38816a74f0c249d2c6e127094e8e2de871b26921c9a9d0c5af09314e7e06d813ea73b07d4305539b86124e161da9384a7330f3c2ec81990dea08b41a093978f9a1e5a9a7c5df269d4e2e1e0938aa72b177c2658608a727135c0a85391820a0b929c7c791102d4e363f1885ca717171c9a0538990c646629c3c5db01f208b29c2c3250f8a21a4393538386fe02640ff5381877a0f648bd537f8776170434a8728a6fb0ef49ac537b89a6152a9bcc5dd0b06182a982d30509314dde0388116a6eb21b43ec85eca6e716f48cc53718bc244da9a8c3e126a14dbe2b085f4a6db19fc2185363877a4d8a9b5c0b504960b029b4c15f04214d9e88f9198a6cb0e6c161536387b24d863a083f4a6bf16f436d8726a6bb1b6c89a535b902613a29acc3d507e913c627885b4a6af10842935355831a0d029a9c3090fa14d2e2ee934aa6a3041c8ba534f8b86182a9a6c37f07ed4d2e2bf860aa6931d6443453478cfe10d29a2c6dd268721a43ac871ea683035c10f533f8a021b9a99ec26705c94cee3ae84aaa137171c8d0446d8b8e087a1c7c08123c10ce63249188866b27e44f780f913d50ac6326864f2135064e02e8121011502a611d83ff0ece1d948f8912d0e9e2194951842b085a0ac41538339066a064c1c7874908da02a299cc6512459449603c9124a66f19bc1315335a312049c91e533380f63aa28f4c50123d14cc601a8127247a1a42997cea905c606e408b532d824e0002995c5df0e754ca603e92e6a64f46ac01b9302a58718a496153258946488a98cc3190499197632e9318a647191c18f808b26431e7c1294ead8c923ab298fc5e522454c7640d851e8d2318fc8c442a38d220a8a98dc037011d4b6e018805d25b54c6602b841ca61b14c429585b4a61711cc2da47a38f46094a981c63d08213f9602a8fe4a52719a49495301810647b297fc66910754b8e18d92e2a5fb02048f652e38c8e094a96cc64908214b4e333803102521284911469388de1a4a960c67525091e8e3d18168a57702349218262a55b1d14946c76f01854a260f69238a44f10ec43351e380e204bc0558eaaa31300ec15988649ff701047f8c31904a53cae035832f04c93ca62d0854c8b5316a43044efb8086192477d83190fe247941294f1780de19bc9494efb89c6104a772c04905893ade3248865233e104a0c3c1870e893ad653789f703162872758c3bd07de3abe1cd82c68e9b46cc3a647a38efe1e8a756c0430826137c0bf449d8e860fac39f4497892e169424e40fda25a3aac951802301f91dee337806f05a612843bd4eab8cde01bc89692ad04c53aa6171867d23a913ee27d92d280db01b496c4ea786f60fba743c5f10eda20d23fbc069258a0b543fb4e83854218e2734c6712551393e2e6885698eb2edc0c48c7499231e2c8824c6d872a087a1a2c345038527063df878890cf019c8c447b387ca1e0e2f391228ef3171424940fd8656070a060cf550f661de43d9827d1eaa030407e87830f66270403a91bb10ce3d4a52dc03d244d27063608f288f671ecc74648679eaa128c4338aea8f673d543c187b31cd24c047348f5290cf32440c6818b18da3bec5d6485f831a10b23d9ce8d1e9a1e0c7aa87b30946219a3c1cf5513821e0c75380752376) (ReplayFast.packedGroup 6 0x512408b82e31aa91d363458187248e361c3a686b91b291d3634585b30b4e12540c3924719b2083410584071a3e0914016868b07460e5c8fb82c11a8e08ec15980551a1632e46608cd9005e081c20c9329027233dc5198a0311060174052946902b61d32997d1f70929491e34585b30b4e4b1c24a52258d7232ea8e3c08d24864a4a8ddc0551a1146be68481d71ac1150603085412525458e19c919f25b1347e8f6868b030e082c1068cd91972361c6aa916300c2049c0188453011a1d9c3b291ab225a1044309883b04c6347c67b468b830e1a2c69951878416081c02981f502f1458e6b591f705151a2ea2883a3072e192c34582c10d12095c9574e6b8ce61cfa6c8cccd1aae35443fb8cea997f0b9ca264cbd806200dc668468ba8a212043458cbf0fe6514432583a3073a32f496482e69abf34a42208d2a997b1fcca2884810d16192c6af9453289a0e5c1ce8cbd147e4b441cb839d1a96519c2664d5fa89a04dc650cca105f20bd45164cbda89e09ec1f74cafa30e20d2650ca2705fe28f2420c64926691a2e3f994510c963284350868b041a082c3198631005a2104a28864b194b471c3504ca3a31248940614841996232ec1d1839d194a210465182eb05aa32ba420d2c11966199c13b8cbd0c8a00f41fe8cab047646243ce87a510821fbc36b8414995f32f413b827b195632bc159831b177d32966588cbd0c8a32ec1d1839d0b4e16c465682e705a6513465180671b22014c1408ca50a22357c6574d91995a32ac8c4912f2525357e273831d18151fcea288cfd0fe5352e6a5844b088235a26a5cd6508ae35da665c0350062332a67ec64b24591fce0c38d328743014c9ff435380c61fcc1a943478e5a366a0c3d451068e0e840c3848125ce33f422c844d1abd33f6659843f1961061e1d08347041608343f291f7030e32846558cb5056600ec34884450f4232cc8d9932928d2328a0c3c3970746083410583470fca47dc16083a10412118422f844d1982361466a8e6b1eaa35d411d82b30d224ca4987879d0f4a04e46798537086e220c50a80a500ba345c0c381928fcb1f9422c845f1acd1f9665a845119610d26a358d08868f082c10687e5068e47dc6a58031024e33f41a48d4d00c602343b391ab0d6e4c0c6b643a18d6e34da1a4ccfd0fca0d246c883a3073a083410483a123be1a0c1738117026d364635b8d909b3b017402f8cf523d633926a6c6b71af533f6106820b068e47dc6a68d5f0fca352c093803128a24b9c67e865f0cfa35440309449011a33c43b2912d107933f631e868d00621ab46ce8cfd0ecd367601892db011a33c403082e31aa1357e9738d649a9b1f941a483471a96049c018820d041647dc3308063011a1d943a7932d0a2a35346b4820b041235cc3968d710e1620bc6af92471a2535363f283471a96049c0188d9c9a97083410591f719a21adc66d803725ce35346ce8cd2868f352c3f294510d6e0d1c6658cdb006a4b9c6698d4d1b3a12046684d9d80c602343b38d83a3564c0a1a3c6b70fca360c1a38063266234826c1d2e71a6d353608c919b194d352e3608d2c9a3f0b34a2643478d0a16cc2d685a70b623fb499886b700c2017402f8d7b1aa233c468a8ea9068e0a42660c12d024e335265fc12719910e868cd83a3072e0e741d082eb194e28fca27868323aa46ec8f5853506b609cc1bc82c114c20bc45174ca78242049c66147e58fca1adc65d47f7814a047425387f68fcb514466087e519620d2465b8ca10d0a083410492e7196619843968cbf1a3e352c08b92a9194619f4034882f085a329c28a94709a97352c0378069195a0b8c6514d4b84160824417842d194e14540df943b038d347e01e863d0fea33f68d584108fcb51441d1820b072e083467e4349a8a20e8c1058397041a1f941a48cb119fb19548fb82c10d6e465c65d4349a8a20e8c1058397041a1c5438787091a3e47dc1608cfd1b0633746b18d4b26621adc030805d1b3a356467d83491d5133f666f8d4d26621adc030805d1b3e356ca2b8cfc9b0746bc32a840504160834350863322c5347e6b78d1f1ae11f96a28870f0e121f9465e8cbf1a3f194c93847e58e121c5401b932f0fca1f9c896874f0d6e51e4a3e8d1f1b06018c9968569011d347e68f867b0cfe367aa3ec06104c60bec0465479a65e1adc384865f0cc2198c68f8d839af636043968d82a65f4c9c3b34cff99fe1cb467e532d80c610b268fc5550b5a16c410691c11a3e356c2a68d9f19be4cbc96d8cfc9a3f10e468f872d19b651e468e4d1f9a3e51e467047e5806e18f420687e50826137c692947f024e4cb404681c928fa0184103817d1a0551f6a3f8127011a018c99681c90416083412282732902341c02c947ca903081c0be547f840e33140be81c903ce023c02f8cc6a8fb101c016547b8d1a4912a3cc1d32659499e105820d0c6a499aa3bc06328eb077404752af84160834957547387460e7410682090ce219dc1738116a8e3082c1ce83a1041206fc0e381ef06b151be3cf808aa8db0d6c8ea5451a8a234d2a35c05f0396022aa34c0a5023a030aa33c60507e951968978250a8c734ac21f8d32a8c319bca245451a8a2517e35e8d32a8bb117c9948d78a8b71b6c20a5459a8b235d422e8d76a8b3111c2258d84a8a3514433885b30b4e49ec24d47e988221fa40465457841a)))) (q (q (ReplayFast.packedGroup 6 0x1d948968353012633d40f78cec907711340c3805b0d1602343b2912d0ece46ac330844d2446128c69a92d71aa612049818d4e868f061c02d868b1a6a336467b80311a8a02343b2912d068e346c03f8d550fef19bc41d43479a6a33dc66c81871a8a1fdc6ca868b00b600c404687650e9e20bc1a38d98a30f461c2268d459a8a111c6c351879af2352622f84591aea12046b24d45889a11042408d6a9a2733a49628d489a0b129c91147e5830e021c041828b073a061c03e83a301060b94040805b0d16021c69a828f0fca232c6828d1319f21adc67b4d13a8c21d948968d0b107a4bfc6ca4d0b9aaa1adc6ab4d059a6a120465e92d31a1611646a28d4f1a26461c41e8d050f6210dca354d0ba5a632f466c8d1b1aaa2f146b580a508ae342a969ccf708b233ba3f2c087030e020c147807d0102016c008868b25a61f9467b845f19e51f960438d352632117c3f284611a2e33546a993ab1b0a00c405282d109fe03ec684876528d54c6666c8d1b1aaa2f146c38031014a1174685c0fb1b1e1d948c3946b1a154b4e03e80810106016c9698cd91a3633dc6aa8bc526314b4e02d8083010201f43608cf31a2e33546a994610062029416892d2a8c34b6c664545da37e1ca2a29cd5305a233caa28c6ff06c151360d681fca897466ca20c12f030d32fe105820d197d4cc633c86aca65f0b3499747a38c8e0c7c3d1532fa25a098a98cc03125b60294969c0fb0ec90cbe16881d1065e064c921825ea53344bc4325247809a039291ec20b041a0914041802c8eef19240218615a47a219207dc23d0eee44b4131825f01f618540c78744a44b160c21851af894634aa8b1c119022544f6223945c9fdb01ec08b4ea99b124a4c6a94d978b820eec3944d61a41e351e88d83e89a8b11642308d68894b346425284a31af534962e087289a3316cc2d685a70b6233cc8f984a119e1336e2b3818b1a3126161058207253121864308168919719ec954478f89020b1a345c187199204740938ce700e232a20c3d451030e1a2c24083a3072e0e7466d82c104b2095c34e8243050609fc95792670c72101c6a283ef1956082c106878f130a26bc69280a106e2232a6a2d451030e1a2c24083970746336c1608257255e096412192670d3a18e4203827f05060e741f78cab060626ba66dd451030e336c32b804904b5336ea28868b090234a40c3868b199200f469082b306721e848d9946919b5347e021916299b751046734cc187de328252dccc114b610fc22a8d76998335946b584491ad1296e52d8d78997f188c312802c9957518c6944a5b887a363a420c44508a235923a6c6b719b51a2e2d981870d16169c122897509291a2e34587710d161d349948d2a8f3f16cc2d685a70b62334c1598fec8d171d341d192471a5a061ca28839d05ca2104345944f1cd21e7c01d82b3178a1a443d087a523661fbc6558a5b289532aea348cf100961fca5e2ccf705a235523cfcd4105a233a2345c841073a0e8c172874d072e491c160868b0c5a24f415991df1a891a2e3a6818704160834345879f005925d6105820d080a012c01648418e9a061c669879f0fe74abc8ef479f8b66169c02584948e9b34b40c383a304160e74106874d0f3e0b943f98ccd1986049425182d112ea290404e802c8fe70e8c3cf85b30e9a0e5c92382c11a5a061c2d38495073a0e8c17287f30416083402592af005a18cc4b886ad289d1fce105820d08761fcc02592af005a18cc356944f127a25d4159913c8fe7350c6778d4f0566128c1688bc48f3f1d341cb83a3248e0b04696818728a216cc2d38cc90f3e1254105820d009600b43f98953056634823f9c44508864eac6a38d8f09fa13fc1598d971a160c7c4a1479fa8a2192ca3986888ee30e8c1ce8cbe8e9b16cc2d3840509291a2e2038d2a830f0e8c1ce820d04121a2c3a6879f196a35d466087f31b12061c1738d53022e0b4c09c8cf3094e29020c3c68b0f3e32d43a68d7500c632ac6608cd5030e1dc4105820d048a347c7aa82b304f635848d78ea9005a10146b3844110813aa60318ea900aa11046b351af9ac234248d791bba8de4c62754c2b3011a4cd43b3864923e2359c98c91ba9a3f1a2c0c3874d04ee1dc2686c66f2445340e6b280630942128c6b68cef0d1a19c435682e328c2353a655c20b041a332c8fb8cbc8f3f1a2c2d9820b0b4e08343cf8d03265e32aa681c79f244a0e5c1d1824b058251440c3868b0e9a1dc432591968f3f51440c3868b0e9a1dc4325879f088e1ae49168d7a8f3f1a2c0c3874d0ee21e7ca28864b0d7248b466d479f8d1616cc2d384951a3e4cc420283970746092c160868b1982082c106879f005a04fc440479f872e0e8c12582c100621a2c660874d040e015420c8a2f16362fc409c8d031a0e05840b380010f3e0932681c031041a082403192d3266a0234309876723e2093408b944902ce340c68682671d514cc634581870e9a1dc4a2885b30b5a169c2d8944d1fda192c9699330a89b1a2c9234d1f85661a2ca2881870e9a1dc43258d1f25a6491c998d22d1a91491e2d9820b0b4e08349974d1f856616cc10585a7041a4cbc6a247718b66082c2d3820d19b21dc41598d1e8ee3336465c8d871af233042d9820b0b4e08343b88d1fa65e351a3b8c063088e00c4106820925a6023499a8d950ece184c3b8946919ee) (q (ReplayFast.packedGroup 6 0x141e69a806d010612046af44a189121a2a215cd7b0882111c6b684811b1110a603e919a810734d4041800080db34d4000864b25a234ac036820b040e10a40188033085633140c08001085610a40188033198a32f49528cd719960a0466785070e263372215cd350e9a10a669a8831091210ac4188063083e01b4000877104ee10a43bb808d0eca1d3c68984a11a3212949628d888943018c0468767235634d49118667091e4b646b6442984ee0914031820b041a082403d926724aa00b408b8119080a02343b2874f1056128491184290cce14543d7482b80c602343b391ab1ace4b647aa44a1894234da3d7c20b04121ebc6cf882f1a3a099c0e347af8cee099c380477180c60e8c1ce820905ce1ebc0898119011a1d9489687708f5f20ec20f877724463464252882b1aa510ae4188d350002192c34686710d42122424782a5057e330c69a848f091219c434686ad059a10ac171877704d226123bbc12d0f5d10ae69a848f0912018c3bb812d1aa610ac99b914925b11dde031808d0eee1d946a7912d266d330e0318f551a8604b404687670eca46ac89684110c26488c25186ad19d20b3417193371a812616031808d0ece47c420f8d3510ca1ddc3098d671a06488a41ec021249d20ee333866f1aad20c669a800119fa018c345808d0eca44b432588312592107c6c8944f266d20c6031868b011a1d94896818700f61dc669b92931a451da6208919f10c901b60008d3506a601b2341c34703ae1da43d243538cee4c1a036c68300da00440c38d350002192c1a98011030e01446a78d51088200bc6ab87710cce33ac0908d048d0701b400881871a6a000432586830ff20d4c12e802f00221dc44158cf119e61dec67c482b80c20974090808d0eca44b43a792931d524be46bd47f9802212240c346838022061c02884890cc7198c22084531ae9198e6b284471acd0d4e34680e10d410d1e3248ffa8127024c4f88161140d024e0b3816313d1020e33a930680db00448f680019a6a01b4000808308be11642154083800201b469a848f1ad6114c2448d86800334cc0368d350d82000401b842a80031b041a3806d1a6a0004041805b00fa12243418d5281070004360834700da34d404180931aa601841a9409387460e74465809305c90d4e33183528d0733cc090944710790d4e69a83a3073a232ca2482e481070004360806d0106513c1a9805d0d061f96090808c8d071d9489693111a15020e073835280031b041a3806d00021a0c041812106a51a0e04194570d061ebe0908cf28d07122469a400180da0d1c203923d009a1b0469a800109123422000c34700da1b0469a87f90d06020c046800100ba07646ce945706a71adc2d985ad0b4e16c48f980931b110d1e0368d35068e0d4c3a6c037091e34a21a9cd35040e08343a686c10f5e046424480e50fca0a9415f87f106a63d523d7c6c11a6a1ebc031808d0ff31d9c8d587e5a60610aa3d7cd35091235d23a6cd350022013406a874d23564c0c360842a8e9b1d3410582090ece1fd4046808f024207246958661085a14548cd81bf19c6072c672474d841a0824031806100ba354467882e302190d4e8f2882a868f01b41a38d35025a1adc2448d88868f01b41a98d4d1a6a018c046876723561adc9818346885712242478d6686a734d401b86b7068f123c6b640938262466a036c187012601ec0368d0b030e024c03d806d1a6a1f948c3834706a600c43a64353830e016c345808d0eca44b498882d3030e016c345808d0ece0e8c1ce807b05ce021c69a8209022604fc24093271ad90d1e0c3805b0d1633646aa8d950062471a036c7e51a6a461c0498d350d1a061c03c807b0fca016c345835300da334c6a88d15006202343b2912d26221ebc16693311b0101b6345818700b61f94049807b00f234d4346806d06a610ac1a3872d19c110ae018808d0ece1d94896874f1a1e34d4346882f08564c441669331264e12046b8442b9ab61cb46ae43539af233646aa8d1b006219bc418808d1b321d94997933080db34d43468187012601e403d87e506a610ac0368d791aaa346c41893311b3101b63f2809306a6061c03c805b00221a2c41d87b1086e1fe40468001197a00c401981c919a6331c66289850cc201b466b483b8fca024c1a9842b1a6a1a340c3807900f64cc441d8d511a2a1ebc6c0483b830e024c03c807b0d82354c68b88311b1510ae0c3807b00b60b342158d791aa220ec988442b830e016c345842b19b23554018866f257510ae0c3805b0d161b04215483b830e016c34587b1086e02340188cc8885733546a98031288e4c421a9d13d1b0e11346ba434799b2331c6668cdf089a20c2049c7e5012635e46788cd31a6a352496d8765225a4b5c6a8818710763532049c7e5030e016c3458347089a198404983530062023491187670eca46ac3a78cc308561adc67c442b80fe339435186c10855330e0c3807f1a6a128c253842b1a3a20ee346867d246110ae02d882f260610ac6c48d8b0e5a3632215cd35090235b46b8872d1ae50d4e330844d1a6a330ca3087670eca46ac3a7842b094633542408cbd26063342049c44d1a6a024c65e803119863334433848119a9024e0438187010a1984226805b0d1616cc2d685a70b6208240468765225a1d3c2168515107633ac94992a323e60cac0e08cff011a) (ReplayFast.packedGroup 6 0x49fa6cec0b523fd36661e8822a9b2b17041dd8d87042136462aa81fe9aa7042c6a94d8d8e864a826c5c6db0aea4e8a6c4c7cf10dd361e8c191349b0b1b4c3934d81a24602ac68d41e38bce44da094c12903c535ee89180af1a3535d66858b629ae7176c9084d71a23608926b6c37706da2b826b5c39f05cd359e1e583771a8e20ba6b2d11b0455357e1e483cb170d3576a1782329ab71a341614d5788e2346a3c1c27100f61e0a30fc61d0c3d35161cf8395074635126aacafd03322a9a6a9c1090059354611991650385353e5708c7b03162e826a6cbfb01de2dea6a5c3b90b8233a46a4d1830e5133fe37e8cfe9a8b45b474183a49a870f2c1e38ba0809f013c9394d4187920f1c60c4d37804e044269ac6210c3a1c02691c07f04e134766a392109a3708cc89180790221346601181c29a2f0c045f64d15a25e094a689d3312541344603893089a1703bc684c5db0455341e9509331242934162f383e50e7d340e355863899ff1be431c49c38b96270a349c29d0d2533e63f183e899ef0f2c1154cf58782038c1634cf383120892678c6a90d2533be0cc8ced8bb208a2675c5af092533a62e0940c99cb45642e091832819338e01f9322882710fc209432f80c20cba670c2072865337e2e9941699bb0184a3a4cdb889651da66cc3b12781335e00992768857191c2154cd587be4f5a669c4d327e133460829404999f1764a1e4ccd806651aa665c3b326d133260218eb6868b052c1a24cc780ce4a7a186c24106191ed611f87b4852f08fc14b47af87761eba662c06f266d0ac632582b099870f049a04cc1880e49f265ec3d722e920a61038828904b08244124cbb877e0872245c6570915015e02b9274996b0f5ca104cb187c61aac1359190995b17845e2c5850c15270e883821f0156472a4c2c5bd02c20eec108497184ce49a20e2c5df0389218606c93fc90831d0c90a483b8ba216ec2f8474b8e9608a2418c0a500722182417c5d9031608a2415c3db26791fe60d283dd06ad1fce1d7935e8f5f1704109479f80aa13dc9d547778b9a087a245c04f057e096a23cc479091616d23b8c65328f5104e01b863d0cc21dc404787670eca46ac3a784130ab64cb23b8c661006e18f42ba8569252e104a3b4c5d709a21d36a1285208ccf01849884663a3563ab22d6c0430c92104a283c073028a07940e144a58afa15ec2b48c9888570c7c129403180f2045a000c001006232a2041c37f050d00c60418031018301c4a204031810600c469a80c1012e199c0c392af0912123c8ef842b1aee35d42278d64885710ac6b484431acd10ae21e843b1b090d266948d31087a34aa060c0830cce34d4105820d012e061c2448ce71a5a03040168407235e1dc2060cce7073a0914a1a897105a2348a041c0310106061c345839d00ea0e8c03882e50692030403b85ad0b6201cc2a58d3504122f1421584a501323ad2252cd1105a23392215ca5b0902514c222845b1aed0d2603b85ad0b6201cc2a58209147e291450b809919b627ba060c083030e01dc2d685b1006201cc2a58d3519fa0a0c0c3807700e20e7403a83a305ca1a2ca2784a5147e291452084210f3d020e33380311a6a081c2d685b1041a12240728663091e0a9404192af00b601dc03a807100e6152c060842b14b619c41a4442b841a081c07282a50856141a041cd350cce083410380e50d3e123c01880830e9a499c3728d391a661c3c698442b8c9210aa3a6c6671a6a083410380e50d3a0a94244805b00ee01d403892370691020e69a8667041a081c072869f0d1100c6041803100ee199c3f944a1814607dc1444031800232a43a68d350cce00c42508187091e1da46958d2d0ee2128ca258ce68ee3082c10689c3138e00b23b4c8411aea10fc6b344a180621d3425086c11ae912860388ce70e9a00c41ce8075074601c4172807300b6199c69a8207041a08243b484a1012e1a2c092848f01ca198c6b382a51eaa18f4215476987fe34d421f84451ace354c68b865510aa123c11e92d709fe33543d592ab1a11128604b913f147d00c60188d3507460e7424084890942061c03a807105ca1da40388ce68ed301d46558d2305a2025c51f474d806234ca333c011008a061a331c207041a0afc07245079aca359c6a7886719dd10ae021876886a7010c96c40319a6a192c9648d350c9648b41d1839d05ce00c40418071289e0d4c2158097094b1a2c1d18397144e0a0c160442b8d160e5c1ce82a5012e0a146604353806200440418207041a0d4c152809701c90d4e69a80310022016c0418489091e01c404b834986a634d4103820d01ca0afc1a443538b6616b42d385b11aae35b46c48d7b244e47ca1a4d44f07460e7417384a506920d4c036879d225a4a4c754812519d50d4e6b3812519dd0d267aa812519d1020e0008ca880db010c32488648063000469a8187091e01b402287f9006101b669a864b255e1a22018ccb3196a32ec6588cad08761dea000cd3500020d4c69a800119fa34d403680830692141c21582d30061141e6a88441088e353c2408d528693352c2409458806334d4036808308560e8c1ce82e70002021c2838663091e4a940c3868b00b6129409c80790cce1ec421b8349006200cc6624667a5263aa42238d5086930d242238d0728d634521a4c3491a2d129610481131482129468c84a71ae9))) (q (ReplayFast.packedGroup 6 0xed43e08863064652fc9174785a22a0ef43c28b9518865274a424785a22a0f641de9185231a0ecc6588299023245cc436910f0f5e452c05a831d0d160e943c2836918ee130493a8689099a437a8c2c2990dba45cc436910f0f5e02d43459184a22b0f64a584b679a9a4dac1ec83bd053208241d283070bce45ec88a919516822a4c9b486dd298246145b39489231a52528cac299074a465456b92c518be52248c694d7292b1e14070814729b5465614c94a1292a1ebc05a9194a22b0ef41bc94c729561cb488a54d386ce0d029b5cd4d29a64dac17d8b32a30b0ed48c282c70f8a1a54434922ea9b717242da847b0a214dae9b594daa93b4464a278c5aa6d70eeca4e8203077a53745c38c190dba45cc18483cf06d2218c434886d0fa21f14887829326d553761dd820307b20ef4a4a87af016a1a2c36e917310c621a488c87c529ba0f3418483690fa20a4c8c254dd97420f446858c76a93b5274a6dc2fb181d52762e083bd22f60beca4e54d98d2a0b129a9c3cd26a5535e1dd82c7074a1a5434f87851a4a4b144368c5f221e1724a44914b08f2054c288549d959252748ced19d199546561d986dd22e646548c254d5a92a1ebaa4ed4a107662b24a4e8c18a9a70f64a588d4ca9a3096434f82c4a5231bfc94854cf81c20b02a66c6cf09b60c529b5c7af26d60c8aa3dd4cd28f63132a66c37306d231aaa65c31106b153261848322a98f099c1ed9190a98b13347dc54c386260e92a60c6e10b7a058c9c254bf8d2a092c99153b787a64edaa5ec16316cd52eea47918326e552e61b8932d199552dea488cf8a96b090c1228288a967095c07082c4a2f70f5c8bd54b1877a4edaa3cc5c128f135d688c8d74a95f03bc667522787be489aa55c3d306f20fc2a4dc1670dbe0c92a3dc36d18854cde1ee93369ff70f541bc8ffb278e0fba16fc26710560ba41cf82de9ff70de41fb4d4d9a9a3feaa35d4ab10553fee1808b229a9b526ca3d8b7b1a9a2f8c5ec83cf22fe1e547fd4d4da8f6526c5bd8bd9077635341e594a69a9b51eca4d94af17da099c1bc83d316f62f648bf879528d6476c6a68d6b844e06149fc89710e5a35aaa35c37907a62dec1f8839323b63534a358970a95f526c5e5947b16f62f648bf8795241e2feaa56c3cf0f92446419e822504ba039c17254ab873e25c20efc1df0f1952a63368262a94f45fc3ee94a586e60fa2a48c3bb2921527e1878970a8f751ec68b548989ae135418a42a385c20a8aa3dd49f28f65224a528b410dba179c34d913715260dd47c38ca51f055296a44949b99d21e4443791732935445613383d7222952265918bd90b824664436910f03c65222017c02f0dd9528e90a92a122124cc2a3dc30117b22f8c59186dd06d251ec65a8c010dea4f342b28bf4a9430dd41b48ae0a93f0d8c1bf8379060251ea652c653194951ee5918be317b22ae41d9948902be0c2436e947aa93b0c2436e815f06490d361a682e4a9372d046728bd8a933194416254978d2a125aa4ac79110de45caa49d17f0f2951e6a3c9172a9231e2c88f914b063a44d2a44c5c12911523e1d985bf02ce08429d2c5c102ce4e92a46c7dd29170f1c1f45181877617043c5911f230152266658ce9157133be1e78ceea90f18743725485877617043c4886323031ebc8c08728a907067418a54818f1608429cbc1990bb20d049cb8228a8ff1934372547d87aa0fc2a3dd19d064951e6436910f199551de2e09384a5b717041dd92db0f5d340e20584050a110bae3548d0282f700440bd407b85d60b9c03d9254a8e7172424d85af0a2135b66b69472a8eb51d42be8575192d51d657d857115e149de94380a29adb35b493b54739ada31aaa38c6db268551ae0c28226a8cf165429142af855e1c9268bc3031a2d518e17382e9053e4472a30c18d03122ef2a2cc62f0c4e1c023e7c7cf10b90b7e39682dea8af178c39f5435821e50d216fc2df06b1514e31386a0836b06d40d7802ca89f0f3c6855369a6d22a4aa25c70f1bb547d62e491f4a893004408842a3815e0a8aa23c575193d510668880a2a81b1e2ca0653558dea4d52a1ec4db0b6950ce3cb81df8a8e077aa12c2070b9a2262a0bc86326bd50161dc935ea7e3195c8cb53d780a249ca9e0c5e5046d4eee2eb91b1103212bc2ce8522a747451489a536986de2d2a9a0c3d722454cf62e48492a58b058496253378bca06e411b4d879b0e33a296dc79125b54cbe2f388989cd719c4735532da2d60fa2993c6f509a21d2e2ec874aa6470a6416153118b7e4c4298cc5bf075a4c460b08210a60f01c403a82e484df06a413752ff8776452a97cc43f1c2d34460398d109d6b0eec2e08eb4a5b721bc39552d9846601e489152d385a63f6a0dec07303794b4602280a2a58b0eec8a592ab8f224eea94fc4dd0b694a5e7de8fbf0d5e3eea93fc7c90f1149f603981c2a4ef0dbc57452758d0e31ca933c1890681493e0c28232a47b0f1c1b583e8a46f1d0c7c547838bce0f943c15231875e1c9a913c6ff0e7d35ee1d285e71af5488e0d381fca3e71aac90351c78d0e1c7a340c3e30d560b9c3408d04a35f0e6c164518780a2142a89fc07100f207ea89ec1ef04653fee6858bfa9d6f168c2d7849a9d6b1ca48c187ae8597068c1654ead81c60862741ce83084216742944ea9833a4e4a741c4bb084212aa6cfc58109a6) (q (ReplayFast.packedGroup 6 0x51cc36d89caab4f1024202942b092a1a54ad2c0b51d69568e2028f9ca5b71024202840b0b92142499e84950da61a5405a92daab43447c3c58405226a4bfc369815309ca143c4e5559f8b5e4cf2a7ec4e708290cc6020864929fa1052130c33105a60982acec05f2b39217e896874f10be099230ac063006a1852acec03503a2023aacdcdd502423a62accc3b90d3616e43945597877e270aac8d5911f763eb42228fa0ab2b565478d851b1f51565628c85171e49564e2718ee909c23bd2271c4e509c63e62ac0c6432b015646ac88faf08923e7aac8c45b08863e8aac7c5c30c1156362ef84ccab1720d48864115822a182a8b7c3bb22de365a95dc12700c24aea283c32b0a2a141aac4c0630066075c0475587828a07a40e1531b88b24c6aac2c5831e99560e3378cc7225e01b2ac0c2b510c939b615a8e6caaff0efc10c50038b92400c288434d873e0d32988c16103be4c42abec4c901da55e2abdc3b90d365172abcc5d50b72543aabbc5d528b955d61de9180aae70db4a45556782c24bfc4069566aae317841eb8232a86706249088367286509563248254aadf00ec15994690f5a1dd430987a523111eb6663946923661eb2002c005011555b606c8496aad701c4051481d806a0232294c81d0a51492e337924aa0bb0c6c8444f019eaa417418f8f00aad34d4435655678aae20eaab2c5c50c15558e2e18508aac31724284425584aa10520bdc01d02f5557e06d82c4aabb010c971919fa33e1052aadc57b0be935761eb8d5caab306241e79520a243170c2bf9120aaaf17042f691a92269525e41a878b223e1ebc6cb80b5292d48ee97f923b045120be665923b105d55563ad9230aaa70ef4753555187c2179c3d98233033a354a42dc3e9241a17d2410c82110b5553e33a8430aa9b12f450654a587525292aa5c5d10ac217c29ded3730dc24ef2a4fc3b30421104e031841299b700d466d4cd7840e335a754c37d293d33c60b68ea885430a846784cad8b8632b2215c03f085550c61d9943087470e8c0008695072e0b1aa84c0351ea902a603780a881fb01e407e40fb80ca03ea9fbc3af27ed51762dc945ca65b0eb499654c38416530a81ac57b2a113aee81a8ebb05a63b4aaa2c3b704254cb69968212aa7f193caa2550d81da5432a91c3cb105d36660768d989b4b048408e81251b493686096812b1b41540600d801101c93936a9185f29b5b17543c4878b223220d411581250be5368e6d18dad024e39322bcc5792a0113e627c8dad025a3a5a826cdfb087e37f281fd03f088241322d2d53d1c1254fc719450d8b5e16942865549876e0842161c2430585551e2bb857b13ed5406a8089f6aa8b014420e5543875a084aa9ed53d211e110485942c3848e0b0aaa0d53d1c1254fe21f8e18aa7b113422c90768af315e42b589faaa771a5400055398c9e1072a9bc1852a4154ae121952a8ec317543b08226aa6b54d444382f1110154d617e82f7127954ce06a802caa630f7c1ab540f8baa503c11344f9824204946e944f189f213c2a97cd0507ca10e4119552d89b21bdc2a6552b848a0a1aa94d0a5219e1134712552787be1cfaa92c36307d1532e1ef86f9299546fe2ea91be9b47048408e8da2aa3f15eca8f5523a39a08a2a90c5d5281e08a2a8fc5610ada2be2a8ec6590dc5396ea8e8e5b024e374aa8ec12b025a368aa8dc5610ada322aa8cc62909b9545e03b813c9ee30b541688f70a06b0b5416890348eef03643bb55158fe60ebc8b755138baa08aaa88c5d50796543e2f991cd045554361e89454aa1715dc2b68c7eaa13158455b54118baa0f2ca0855078fb217d2a82c57b0e39540e1b689f2aa0315bc53654ff8ba2147aa6cc36f14ad346600d8d18a8ef172c66142d787a2081416b53e1a7c20c92a33d467233135561bd83f69a4b0eec3c5911f0f5e349405a94d89a2f1b74a3b42d7a2321f243e8822505ae0cf21a1c3a506860b92308c6110f0b345c88987849a9f35546a746118f0a0efc30847cd879e1f32a7ed19f068d53ee3558700a9f3196c37254bf8dba52fa669c5cb19a51a0e01b8682a9ef172c10f54f586f20c52086cd75021a18e2a79c079037d53c632b825aa8c30d441d24d55a8c23552a77c0dd29db05c410c54e386960e021a8c35129c551260099448a9d707ac11954e98026004408747a991321ea241ec6dd2799043641e80270219539e3448288a9cb178c9f554e382961b3418a54e1a2fe1e54a275397879e4e5aa6fc203040a2c42a53c5cd02e2529aa4fc19f293d53764319158a9af06ac03881fe9abb17946ae4ead87823ab2a56c189295952f60af94bca99f179494754bf8db6317aa44c69b291152c61d48324904f0614413432184960c82a53c0df0435211611e884504c152861d78728a93b1b9c7f04d578b56355a3e6c7970f9a499aa4ac29507621d42a44c6dd0e49499e184836724cd1cae1da872aa8731e543e18324a1bf004c011817e844303741104785a1be1e1219fc309078e522ca1c833ea90b095ca6747858f0a0c0c08c8c4d16aa45cc436910f0f5e04aca62536b84ce0df43fc53698766529a93ac259058946560b38ef4a30b11bc998514b8b92133424c50df8f0a1d0a6bac025003e04326a6c6f50ab61c6a5b3c023003a04423c2cd4d26d62d9c1de91150f0a2d045a58b110dba0c241b483cf1aea) (ReplayFast.packedGroup 6 0x550689b9540a65f082499748dd80d22372ad7c6a3095d56b62f695a7a6ce20d29c7c5c90a2120be1e8882ea2ab4734aad504d87b20e9281fc5bf0dbe4552276d48f271e13b2700d04d207e38029c2c3730dba0ebc8cc938510de0e2467c499981b212524b2c695093524464cc891112ca18c431186350dca1a8434d86dd1fa524460349113122156461f38742aafb564c7775471a8e21fcaaa9c6ad1a0919ae0158021069619aaaa0c62b0c6a1c04a9ec3e528414f9e2e693e6a09b41342268459207550ae2208dd6a72f0c241b486f5272d4c7e0a98e4ea43b0ebc91e51d5880e3eacad0843f1f9d433e40685f4a187039c113490b915e242c0c588dc91f701a447d5099899217ca7b6d11f26e539f6087925e8817081c2054a5ba2261a824edc74127a9235e18493a48e17565478f463d8bba152a1fdc62b0c461a241fd84050e16235c2038a5b0c7a39f246bc3fb13b615dc2be88d693b7276c0508f6ca11f178c2a54f9987ae4c7a7b6c4cd0e153d661ea921c9de3554c8ea4e7d880a39f421e8449213139f6203840520fe11548614e578b8e182a1fdc4051cfa0fecad08e5687f756841fd4ee9856a01b2242c2b52b050fee20283fb1cfa3eec21f86bd21210fee1fd95a11f750fee2428e7d087e0fec20286b721261ccc84b4e7d880e1a1cad090b285bf0f7c16f4e59856639f272bce57210210fc8674e57888a10ec8474e4da172110484a49db880a101c4ed95a11ad354f4225846108ae41e2694c5e30b6932ae21e84491c150956021825493b71014203862b0c46276caa086891c65276e311862b080e32ac21e89da9957188c31584051c12101c70284490d12382a4f2c4551c35276e22a86891c35272e7c88fa10882375245fc5d5079e39323f6d59911c51fae0348900894f0f848914349897a240211dc5c500d208ec1a495aa893f1714a15440b8b8e56aa1a4c20711f508ee2038405047501a62038405093e01a411dc23b08160d24695843b124d102e2538409081618f438585fb0c0216d2385c4072b42564231ec4090816169e2fe86030b69129e11d84071f56569c21e89271f890fee2028d688477272c20384051f3a3e3469484430b4e3e42034c49f080e1014ad795a1094e3e347c78f93089a11246e78f910c7a1c2c2fa88350f16447c97f913500d207dc3888f7880d300e420284071f1a0fec0108019014604cc7498069014a1fb411d875302b2055445f423b847a08ec3f5470b8e1626623f6c7b10f4a4b5c34887eb9eca09d47a8470b894e10142038f8d093e56847c984491f2211346e7820f0fd63ba40af870b11ae07dc7bc47eb805600640f981788e17188c31a8405063a1b947cc463d894e10142038f8d093e56bcad08f9308923e442268dcf1f1e008400c87af1cae1e2c3c88135106a21bc95f80a30bea44d477481f713320c747bc44a7893e56bcad080210c7a110421e843f1f5e3eec6eb86e31f02129c05a81350f5e4afc3c587911de220d443785f5226a0c744cc44a7893e18f421f95af2b423ebc21e8fbb0882375c3718f810042006472f803d094e4afc94480a31de23c840e481430e1620d42fa8999297655f44f2470bab5a52443f6870a894f127cad0863d087e397c3188623094e0a9415b86a11f8d129e24f863d087e56bcad084411bae3ebc0998e9b1cbe00f421e946923661fac3858835109217d44ed84a70d86190420a94bb13311c2e88f95ad226a191420a46e3804200640fb80a3026a04cc13f82791cbe3a6c7ac8f6d0566560a31ec49f2b5e5684203802100323e7c7d184590c7a11546e88fa10dc63dec0fb80a3026a04cc13f82791cb23a547a98f6725ae44bc8c446e3893e101cad08fa31f5611547d084051956188c20486352b661b8c278870b0e5e3ea2ad9c4072b423e8c3888fa6ab6344bc97155af893e5684ad4c407080a56a47c684451f2556a621d84511f45569e20384051f3a10ec7d555a382c23bbaad0c62b0c461a2297cc45925f155f631186350dca1024202840b0b92144424d81530d2a271e4e392fe8ea308fc1208750aac70f44abe543f90961b0a96dc4a70d85249e4938d2d0b4e3ee26b4cd691131460e36d955693a71024a1f49cb9396568c20285fd0c0634a444c49cb880a3e3a2d3c6010bf62262271c78d102613aa24fc4e313a6169c2e095631396127cad08835292e17cc25a92da938f460c6cb449f8b4e101c7d0849f106a1724ad4449f89c6274c2e085f50be2127c4e3556389c6274c2d385c1080a558c7c895ad106a17d42f884b52b4d56b63c5911f25fe139c89a556389c615b44e944e38b4e558c4e586db0b4e558c4e586230c6a101489a886d221e4bfc37184e31f81558e202840b0b86558c28586d302a63652ab1c4050816558a2d3c5550b4d56ae2ef8898ab531014205878b223e4bfc89a81530da61442493c6051a7e56b22d3c5a72b4e56ac49382092b5a56a2ad5c5db138d569ead385c52b53274ca4bc5d3138d169e2e09497096a56a42d395ad13a617c4aab95ab106a17243c589cb09ce4bfaad6c5f90bfe22622d3c4b50b4e56ac4e986051a7d56ae2e08405081617c4aab88350da61e2c97f815309ce14444e555a9ab52525e2e084052b4e17144e994970be156a6ad489d30c0a568aad4c4b5080a17d4aab88350da61e2c88f92ff0f5e365c0a980b50d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6aae6c7e706a5572e31986250d4154c612282492a61572636d898cab8f1a847e954d387a60efc8b6539d8612534a92bc09f04ae0a1a728c6ff0bc6495c17592069b6734dc3d94da589864e726d0cda51b4236cc0938e50a30715b48c155c3899212f44fc55bd897a5172abad57510694c9e6558e04a27706641b486f5079e44ea6a3c55b264d08c66a382288037006c0088230ab7716f43b655ab8bc236b2ad4c3e122e9568621084b0ab2f062c2b19520aaa30f84083822eaa830f8400c42318bc20b2c0818230aa67158c2f85425877e171c2369425220d525e89192d9138550be2e891248def1bec37b8638a857158c41d527da4fa00549445425aae2481465e53118aea0ddc988540d8bbe1d041ec873aa7ab178441253bda232440a39bc5e30e6d4cbe1d485c1297100662f09175003208ca992c377075e446a8adc78b223e456c97f52efa232483a94cc6dd06e65552937c5c727a913b62df816709d9494e01a8061253209923f4c03708a601843f45245856e030a902c0ab009a00628ead1230722087a3f2c05d0fc9472e03e91e0a39355e41c1945ca24b16dc2f8510b90c621b488c910f045620c697f88310f5d3bc61f291649cfb17749774dad8b8a132c3064665833e06a431a42618cca098200cc0192249357600c95969aa70064aa84d45803235720dac01903690b2e00c82ca85d700641754d378032354a681c0191a8933fe00c8cfe938700644e1477180321dc266fc019285d324600c91c893a700648e540c78032031a4d7c01924a5257e00c92448c73006431c402d803200b24adc05f03a2022a4abcfa31f4e1c447bd49339f8e1ac47d7412382464c92496c92d1ba210f46e7492d88ae112c7c6491789a224462de93bc8cc705140f280470cc5242e431922e91e34d1c2a548e98dce49bc28548dd8c961a8240ec061103918562238614915f1b7c12948a1826a4b42445c04700e60794051487f897e442a423c3cb075a16ec6d682128fdb0dc488d47eb89a615fc284466b87b2515a31ac019019254ca318c01901a24812315c015108d188e64c855b192d127e00c94cb05d510261e583af07d110161e59520869f14747d04349875a55ca11dc4c90be9043e6488834821b0ea41b883e88043177c39b4019803208ec48840198bd20064010874323a90066a4b8021135e17a431586230d1200643a18fdd1f9e0ebc35a86af28b901a63598fb080570f7c39e40278bc64dea010c02b004e0082015c49f0b722442013c3d9237a1fb2010c49f1222009c01085d5021a2372010c027021a2374010849f122217cc419911907b2009c00c88af0af6556408780e70056178c39f86ff00d223c2087c7ed0032497cadd402b8ec201a448540218042127c48893c30691009e1eb87ed00420ef41f7849f12220064ae08d050bce255c119866b021a00643f588e9115e1a9c2bd8fbe80430d3c01587ed093e244400c8021004e21fcade88a1021e497c445840907a255e21a7c7ed077a008401387b302221014979402b8056043688987ec805704343d98019021a0f641048d050056008469b402b8fda0ef400c802b0c6a0a6448083a5069e0c52086c7ed003200840138e7d093e043448888e9115e23743f5857b07a2337a086c10d0fda0ef49ec87ed0c560084778410d92ae00643f6890111d200643f689010c6218ac3118635021a24b400c89171d3d24b620480ed1259245e35387ea92030f548c848e3877a4f6244cc0d70581221643687d92ab51fb6034888511c61fb425a849f122224042e9957a910b4f0c44285cd265d221644c849f122216e43f684b5126620cc41a9119223e274c442891712be4d7c1c18d0b12b5274e24f89110fda12d444c85b9128e24ce2f995c30baa24ca4a3c835223e566244cc6230b961fb410388990b9e12d424f89110c6a1b9468185550bea20d488f85b92af646644a34999a81a20d24abc0191a0a179caa04927a33215849ba49198dba555a47dc5b926ea566244ec1f703d6153a1a4c06906911fb63f6895711f60c0444e48fba78623ea3f6d5a12b51129e1df8ea6893f00649044493888a117c702440b81b61252204c409111603bc48c440981f203c443f44078b7a13440b193bc880b0f5c104802b0c6a0a64a1543fb820e129a00cc06907f6244400c95bd07f6244400c84b506921024202899887f7006425a849f0d2a171400095aa8033274c20380190812101401383fb0816249c07284cb0ef10fee20383fb0aaa24443f689d3081210142e6849b0926509406c958c8fdb17d441a911f00d21fb24e9c4070c62188c35049278b8a18c431186a113a51b8e1bf89ce880f444c20389270dc653d63a18fb88dc71b8c1f18407077a0a64015863525e634b4a15d4f507491b8e318862b0d59101e493862b0c461a241fd84070e86475447d4407880e10141de83d907de23ec3438f931f461b8ca15545fa8be0002493c92707f557161db82b70425570e2b685f4933317344cc49cf877e0fba1fdc3fb139e509447d49cf847624441fd85e30e66273c2b08fc4ab83041c3d9511baa46446ca2155a9ab52101c2028f8f1f3e10fc7d748af80d222baadfc18b1e3956f625e84c91141475620291d51f3956ee3f5920f11d301a447455b9889a381aadbd3bb106617b2adac421095156ce1b986dd0dde5552906d20d07d1) (ReplayFast.packedGroup 6 0x177c28488ab06ee0ebc46c83cb12c215fc269890328861f6c88c83cb046248440c288ef0dfe15323f0c50911560ebc3f08d6711b11f863f089b70a1222ac1f388eb07861b7469c83af04861c9434a83032abe21e23f0c361079223949a8830310f10d8648685b906c2241caa58835223e466447543618a1224344558377075e091412487e111de51441ef86ff11b20d841e581852ba51f8628488ab121a15ec2dc921d0fc21f642f885d311f9240e2ed88fc8a1356cc47783c706da2584838953d20e2134c2c085e3120656cc477836d0c4a18dc46c86e511d61b74ae48d63121a170c28485b508e649aa838d5b311de0db4481862d0c6e1c0448386f50c4a18dc37288eb0dba41c2481d5b311de18b431286371206241c38086f50dca23ac36e8fdeaaab16f436d855b2aa93616319862d26a2554a481d5b311de0db41e383af120606140d388d91b0a164c1184d85875e56cc47783c706da240c0c281a711b2574c48681e706da0f1c1d7957312c21f74890911f1b09574e2ea82309207240c48688eb2b9254f446c4903920656cc47783af11d6466443787e32ae556ce1be95b29207160c2ee85bd12063d767ae937aab6756ccaea8906ab9316e48a9c3af06e6454aad9c2450492572446c9371034a0f74486836111d616e42b095b2ab930df4ae453958b0a4e52ae5d1a92a955726a9881850bb20f2c1d788eb06e608c2730d5cf1cc2394e15b8e52a9830f1c1e4916d128625aa729c2b51ca535d66ba83892981571e18494c0ab471754908553b8b7248c29d1d3a307d152d62b486f50e3526de10489b69a8f06646a3545187ba091412481b928a151fe2e985f0a8cb15b4892538d8baa16ec1f4932d0fb61f8405a91190fb208ac2f980e7096a04e2914d11f27bd45b61e583c7123d181e2ee857f0c0d3fa62ea857b1ec716e42f84f1582a644824b0d5151205250e122824707c225821d5c3a90756250a6acc8b9286223924e5c56f224926de1f2916c919f26dca3288ce936f26dc4e5898c99f70ab43e8499b8a72163a49fc3e9271a1c72460c8c106060bfc44048c191260c044a642f385e625ec4cd8371118124f649f893d05fe25b249fc2f505f225320c3c5d51b3100961ec802481071b7448d4025804a1a6c7398083004a18941228017048e007c31b82491e2a0e940c3953b0dca04bc172893f2bb235641688cfa9e2b0fb431286370dca576435e828521f539ce31686251cdf1a24a5a43f5856e0ad47374083804a39cc1fa83f7077e189400b80290c6e090c04192290dca3c54aec82b51ec13c56121900f1ec63c521face7307e93d8e15a8f629ce7009412382491ce60e9473983ef0486081c3128017005218dc69082b5010648a4aec86e51ec63bd2779c6dd2b9139ce1f6952a92c3041c1724025800200948b648df9fd20acc739402591be0efc3128017005218dc01283ed24523bcc3728960804b18cc1228017048e18dc1218025296a568ca3f88dd01ca04bc7c18f5b1ede3f4c1728e9d06360b444b44ef3877e005c01483ed24523bccae389429de7189431b86e504863be246fc3bf048a005c01482432b96250c46f8287010648a477988b4ab970efc3128245002e00a431b8243050e0fb491486e512c2571eae58eb492c3090c4b04ef38c6618940af86a11de5020e12282430105568e31988dd0c6e090c7308f831eb6573ca3f894306363f4aa9dc017003e009410380e5030d54d61238249077a0b0ca9d83a4a91b15bcad154659176059c455543589120b024e5c15f120524b649689caa60b171498252a386ca3dca0a0c245049205028a2c0a12a553dce692948c9ebb18b400f91de9aeb4dcc69cd145021926de0b0816311d5254e479948f136d0bce179836706ca2312179c8bb06d625fa10bc2170602250a10bc6dd07be085c12292a304920d643129270842f4a8c1798119002e091c1248243004a398c69c8f871eba03944a98d75074a085c77a831928ca250a6bac2451ee60f741ed8d74a627164c98952a385e6189431b832b06f2575cae986e5286a50a41ee82431eba046400b802501ca091c1038249074a085c77a803f048a3dcc1218f5d0c6618b4312801f23823e9c95187ab23e25604ae354358c4a18dc37295d3023200941bc801f2a6a0f6ca1a5535848a3dcc08c8d759aea3a84a9a82d112d9574e1bc95d32bb1575e31286370dca398caeb95d98dba250aaebc6250c6e1b9473195d38dba5192a69c6dd1175519617e897e9ec7250c45a815f11bd3a368d382ee9d070f4c4e74953840e534a179ce8312a602f405a83df0d1645b417988e5077e0bf44b642f385e6254a741c3db12a6189412282470486573c8cb82e692c33be4475495392a60de4181894c92a7254c17d893c92a7090c4a98f4f048a3d8c319862504920cac1ed897106b225843d591f104a21a847c14961a54610e47bd49538c6618943508363048a09244a983df06b1254eae58363048a574caea89610c5a007c4a991c11d063d9c21089589d070d8cae595d3048a09243fc89131d0603bc4ac4e8386c60924ae5832b048a574c3fc801f0c5a57548e08e8d12e206144a9891312c2176437782270f321e5c3ae91a51d062562746c9130232090c49e8d7501da3a7474a8e8d28ca4a8aaeac24919a9574eae588b52ba30dd44a155cbab96090cae7c2b70566)) (q (ReplayFast.packedGroup 6 0x198c7ed4937a2663f7a331c6c11f9a19c468f927b1f3500ee33781350266399475182b300761eb2283c5071dee0d1c77d879d0f4a3f0c3a787ef249616b428a84df03da1632283c66f00de198c3d587f504ca141c925482d9f520a147928f89105a1eac497d1ab06a524a640e9243110d1c5638a8fc2923f1c547c4491b840e178c269848d19a51d6e2dc86dd0eb64662489c3750dba4d0c3164907883a240e23f8473246523be00a801103852396302858e91b34dcc58648c5853220aa446c5e3111922e63ca9119223e20cca5086bf0be5073e1d687db0fba44643c59103039e084219fc3a9067d22d62f38ef091630f3c6a347ed87521fb244cc167207d224e02094fc9123112c655439988a24be21a6c399069922360d692908c0f170c303488780c24a4a43ac57f1cf921ce1de947c8fd7170c3f548498736340a349c69d0d2518de96c8d5086870f6c1a1433f86ca0cfa316c3b1291115161b793548a1300ec99a43ab8bce54ba1b0c3cf24cd0d5e2f186f70e750bce3a19212858736049fe4249a41a17c210bd2ef10650506050813e803f085c00f80c1877a0b0c34a80010107091c124904c803f085c121801f05860b141e080b506ae14241ab80b529aa0d8200fc01f042e020c34a80c105f221cc44340c18486091c440835705f2090c1238881111a0d844bc8d97113221b44b5910f07563562041c21701061a540a04083842e091c12182c1042e0f044798695003e25fc6cb886d221e170466588c50c5a1894122824310e623bc449401f842e091c121801f01060304179888111e6151434a8d250b82365c41a886d12fe443c4a989b10b9244349ca89bc8a8b090caaf42f384860bcc16182c5078202d44bf8509a9aa23ca179c8930d2a0914123824302820b041c883c105ce23cc3518d251b2e2124436910f0f5e04ac48386c2828302d40718eb511e5030645882168107007c10b808311622314a3c897e8107085c458801f042e091c12188f30782030200fc21701060504107801f07ce170417986951b2e21b48878357199621d2179c20f07ce223400b802904860b1405a817906ae1ebc3c8886f226a1b4c3a18ef88283444c1b040c181c60b0200fc247048622041b08243075a007c06094431a4a1f72060c243048e22044a1888d126e34942e088b8803f0d8c12182471102250c1f38625048a005c00f8029049254ac1798179105605049348637025e030493881bf0a72143c26982c50a8a11e2041c2171122020c121824711021422041c243048e22444408943048a349448d88e50f2a0e44172808301ce226446c94c11205224612191130a120eb473983631ee60c0c1be889091330eb49514881878222621d5c37d2289085e31686251cde22d4012894d048e247c4a5821707562204494882b1286039c48989590796510c2ed8d649253009449e491f923e00941958380923f00944a68245048e0df44a583ab078e55cc3ed9119123e24f44a1891307c60b940738d0912b1247e01288c0916b00944a6836306da57444a588b5042e4514440491b848e090c06d82c0921b00ec65149078d0e26aa481c91f2a26269a47ecf711d3e0b4c74748f78c5a1894122824311df028491a48bb86ca0c24a5848b9906a443449448b187aa54d2439c30305f625b241dc41f08cd1fe62ef873c8dd7160c9114357810625fa11cc55f1075020e1b08083116225ec1e388b881070d8431b84df111a265411c835701060df4a69408386c222344ca808307ce090c2bd94510dd50d5e1b0888d132a020c1ee83e7048a092412187f906ae22ec0dc857b0dd726444db883b0786349441a408386c218dc26f888d132a08e42dd808307961bac1b187132a6e54c2375c88d132a0d8431b84df0472020c1e588b8847316ec43983ad04723654a9d886310da21bc88c87d90fc6552cab9899112f6514448d83cb0baa3fa4115910300ca050c8854637911a0d841d68ef30c6e26544c685bb2a7621b443787d90fc6552ca329573132217544bd9451123518de0148017030222341b086372976278231bcef30c4a18dc375919506e616ec1d691732b924e8c436892f078e1f644d0954b28a22772467c5c125312236472888d06c2189400b80290c6e233a475c6d31e29233e37281792242233a472c88d06c239cc1b186250c6e1b944728ef3075a23ac9d183c50796508449748eb875a4e8ca5d83c50796508448d48e58b06177489081e71eb922e62e083ad04860fa49d1916f265a1f7415b8d252bb122c61b9836d12f52236446836111620eb43168625003e22e4a8a93a30dba26444c685852382260c34489890aca1a1c21090b2917322e48b688d98c5a1894122824306fa539a45cc3c9078e4dc43d9896b020e0c0c44848b186c639ca446c88d11620dcc45d48b1911a0d8445894d3075a4e8c1e488b926a221d61818874911b0d8445883e50c6618b431b837728f20c0c44693511b0a55a494d898912d21c041a586a71f0922c6014801f037e0f9c45883632a620bca458c5c1075a22c443787270106534c1e5911b29722642458c3ad0fc61e44a2192ff1162057c48d48cf9de6233c6ca48ab89964c1243cc5e104651f86265928286c31f84483887928a223bc1e383610bbe14244558377075e18b400f89610afe134c47b91df0afa1a1c2a486ef127d21e63f0890706c2) (q (ReplayFast.packedGroup 6 0x2a60198866811f00cc054408d80663f340028f9b049a486a01dc1ed24f900ce01981d91bb900ce0198f7504a200ec0198f7500c200147cd803702463d7c07e808d0f561ec48d5843719ba023c7e181c903ae074477b8f25028a47a47ef8645082103f60028f9b006e00cc7ba844108ae3ea47e192b325820c64792408d80663dd403080051f3600dc12287e70fe21d3c3b58cdd011e02347e181c903a2046413b8f2525663ea4925851501f909160198f7500c200147cd80370636184c3208263048a3f5218dc00508223e6a18cc32f1d4509de0908ea2848b0b340198f751cd24b4a091c0051f36091409180331eea01840028f9b048a1a0c77b803719ba3f0c0028f9b049a4b8c7ef91330a021ba2126c7a50fde0d4a122c0051f3600dc22084571f523f0c33a8244806700147cd867704fa09dc13d8ddd1ebe3e2401b80330882115c7d48fc3048b4acc9608f251d4607440c9876723e24b8c49b4123925e1d9a019c0051f3609f46ee803704f63e2413b8f5f00661d9c8d591f10b5a560403692e309be3f541528550806700cc77b80051f3609f46ee803704f63e2413b8f5f048a1f94ace8ea31e4a481468f8e64806700147cd827d1bba00dc13d8f8904ee3d7c0eb83470f4a10dc0c98ea300664b047d4403388825622002c0051bba00cc7e6812304fa3dd2091c0331f9a00140918ddc800b00140198fcd254a09347af82811f863e247f287131fbd09360198fcd06323ea4980824c863300247ba800500663f349528fc304f63e2449e8647006a336c18d932084a300247af424d80123dd2002c0051f9a00ce0198481094102a635e8fcc80671af47ea40059dee001475180a91f524b346ee803326023dd40048f5f23da0204792832f007502a60028ea31dee02a47db84831cca00e41268f7509063994052811d09023f5492287750f4a09dc1288f5e849b120c732866f09023f5415b87ac815302a40ecc27d1eea048e00482831ebd02a677b80051d4604942518ddd0066111c6868f7504f63e24ac480a90ece184c8f8827b04ee3e247f88f5e8153111c091403b85023e22002c64f1dee00147af82771eea0a0c1408ddd1f1200cc054803b1f6e04b42a08506807702a42418e65024e150401d40059dee00247ba80051f6e120c9608e651f520acc01f827d1bba049c031827b1f1202a48dd40059dee00247ba803f0c9e121c0ec8fc304fa3774096827b1f1202a418c849109fa10740288e65056609343d087a5236610dc00244919dee3e2418c8ddd1fbe338c4f8806303f24acc7d441d99dee00247ba848709221554043812d08ba07644fb827b0401124613e8ddc890f046425a827d1bba04fc24793011faa3ea432182b50c2907760a187a2815307740eb8fc3254a3bda004c0a91bba00247d492cd090d0ce69748338890f4ba47e683398d6e3f6a132c0a5121902a60048fa9006a0ce47cd84871f9a19d424884571f8647ac9608f251d46099409080a91cc912462438fcd06723e6c324803500c200247d485091cca09949608ea284cb0484132448786723e6c0048fa90d7a121c35b8fd5059a232c7ed433980c200247d483391f9a124494992d71fb64ca475144a18d823eda248c0350f5647c434895811cca123c7ea433980124b1c7d4426580123ea432482652b020ce47ea448780c21164333912d12850ce624487e91f6d099616880611a7a1e743d2912d086e098c3f2865f08ae114c7e18fb708ee10c407dc487261902a602182d10672029407d879c807721c47ed4009815212840048ddd088e11047db8f9b10e23f6c35984811fa9002625080a90cde01bc0048f9b0086192421d843d1f6e3f0c01d82851f1209943d591f12312560473284891fa909961318cc71e560b347518f2500e24b7c9444009894202a4337806f0096193c20e84df0cc6046401d8fb708863f0c94592a51fbe3bdc01f842b0f3a1e8489691b3198e0994751812f1cca0acc06180090f460a1424846638152193c250804b083a137c3318fb708863f0c944828525164a947928f891fbe3bdc01f8143039a1e8a331c0a90c9e01bc24084831faa3994128879d225a4a4c283d22d1fb51286337806f049612846ee86631f6e00ec2838f9b0902120c7ea82c51cca394c1288a2f0f3a44b417d82628a0f02a42508ddd083e20b428382851f111286054866f00de00d43bd8fb70942399428481272576190c49482cd1faa39a47ed477b806a02a4337806f0ef604b47ed881d0ce21d9c3b291f1225a56041318fd5059a4aa2250c4831f365734337806f225a098c66382cd1d4604c405581131d5601e494e40a980de3f3431f84a110be3774360850901523eda42fcfcd0942198c7db885f0d7a3f542408d1f1f3512867e6866f049609742268445087e11246ee8fb71f363f0c01d885f0096128434880710f3a3a8c8968cc690bf3f3473280a9087e120c7cd40a99cca18fc337806f1a7624fc6ee8035128644b43fb86671d460b3409880ab022201e4792885f0152023a4a1c0350c7e1d943ce808d0602219249fc63f127e1e743f386bd1faa12047cd804300da16b412982a509be1b7c2a8c5511fbd24fe89691e325ae3a8a331c66310cf1b047e6466390ce3a8c3318e6523c61e743f383531f36123c7ea82850c86560415a8f89007e093c77b831b127b3f947ef46638ef6) (ReplayFast.packedGroup 6 0x220e8898882900b24ac20184010fd2175c3df87fc823723ac2bf84e3118217043f2811b13ad186627186870b8a0ff41ff8609096a132c23188050fc620b4a21861906ee2332416c87d105a22ca001c8eb09c61a1c2e283fd07fe161430484b50996118c3ff911f0006236c8b9891c8007138c30c88ff0006227a475c71109c6241449885c10fca27523abd11309c61d5c36e885985fe25123abc68707fa0ffc38f885310b2447c40187570d7e118a441c915123a18b41b9934490bf246c9fe481d81fe07749f344e389c623e488982ff12a9138e44184e30fba0eb442f88c906ee20743b98925060625cc9a8889a89c723ac49285e1022a15541078203125e138c2bf89cd0b8219042eb89c4925f178408a885f8aaa217a475c8830aaa2074464885f8b0a217a441c5df022b171408a8608800f447c3c592ff11d644d2001c1c90e22170400380030dba262a3f4c3fd07fe1a1c25c846280eb177403a4619923e176c1e583fd07fe100434384b90c32118c3f480e70ffa46c425482ff0d464ec444148d98ae22362494c243005a106428547e5840a100c20087e50bb64fda1fcc5d9033233bc1fc85208fa723cc4c9411b919a1fe4495400784060ebc1fe840307fe10041e585d9000e1f4c3df876d10061e243ca84650f5e046c115491f897623da271c4e313912436994854e9113248447b899e905b072441647e9913e1fa4444482d8afa20b247bc3cb119512862b2857d11a503762a5867f2509032e1e091110196441c06e84a091e70ff420193730dc23a42416c11907fa0ffc0448dd51f2220b47d044e391f2138c46448d98afa2342465c0ef0c31230648487f9115921c6320931c90cf0ff41ff808908c9217e38889c8909b3e447dd92c71f4120b60258077014520762aa84e30ff227242bf89cc8ff3176433383f92a451fd634384628033171c1e091110196441c06e83e500311fa607c86188fcb081420183ff0802176c25c876d10121acc25447d58b8e0f0488887ad8a26441a3d4c1b90dfe533a276c6df09d9138e1fe84030b7e058427193188f030db4a8a477b8c82206c29047758b8a4b2a3b8c81109d51dae2e083fd08064d7436d8e908c330ffc20085db23b208aa30bd26f11fd0c3610284030802167c3cd8228859f0ddc2044297840a100c20085d90ad21db440d86668337171c304411f86ee5452006c7bf282d002e37f854e800f081420184010b3e1e6c3c8822b023e084a001c3cb075e081430c800d0016001c0018617226a36549d1886310da21bc1b683732232443c0b487af0efa1dfc3c0830d03361f5c11282a9059e0a5a3a7c74126951c562ed80ef26761f4a348c6910bb62332388c3fd08061b6c2de8e910fe51bde2ec86918b7a1a42364c6db0b7a13a2348c3fd0806100436d8683a6b61f52333c40307fe062c29046658676494a331c319046d19861b98d748cbf2364581465388e614148fe4647999649fc9ce46418802100c3b6463987b64fba31ac3bb28b915be2b79373122221b42cd87d9139518ce1b6836f06d22b32318c3af229d18962168c6d0165185636e86e71f0d146e4c2856f219d145e28d85171e65184e016817902fe032ca7b45ada87e21aa2a8cf331e6e145c79a45418a821544545816715d915460af816316b1150659c8acf02c231421abc2d100ce097a00bc01706ad144e00b92048037005c00d4509802e3942283c0170cc9128e00b86f68943005caa04019802e006224fc0171b65124600b9496890f005ca12442d802e18c2209c0170c69104600b849e86a7005c6ae4339802e354a197c0171a890c6e00b87a8836b005c0da42cb802e0b2a175c01705d50c6600b8d3684ef005c67f4275802e270a126c01712e9091e00b8cde8487005c64841dd802e274a063c017018d020e00b8638805b005c016406b80d64a9a014c5a10465009601f81dc803f16e42bb85d3096e56b200bc02504ea007c265802504ea0364012824d04ea007c2e385df0c12189431982470486220435080170052459c42684ff092d007e0128247048609d44408083003d09d604191131181007e31986250d421d0c00f424d804a020c88988f71181007e1218fd71ec20ad400f42458b8e4f8a012c025048a093447986330c4a090c4a686a10d36573c75a40c18cda0012012c0c1004909462e1858c849b0a9400f424585fe007a0ecc4bd2aed07463ec910c82a316e443f414d899255ea091c5b926ea4dca07ec50f090649aa054c14d0b69023e1f187f8811b1a1c7e54083877e081c041407589a615fc2a6404984b24c8a019c28f00920a22004c14300ca1d12002c0331f9a00147cd800908b2377421f83391f5100260198fcd000a3e6c0048ddd006e360c3fa8767000a3e6c0048ddd006e00cc7e686b70fca3f6c75193291f52104c03186610d823f0c216931b1f6e14540e4858f0c0a3f8a004c08f00123dd403a81ed00663f3413a8f5f04f23e243888fdf1fc61b047db8605011a144c77b407580663f3435e8fd504f23e2403a87111fbe3f8c32986c10d6e3edc7ed86050cfa1dc48cb87350e861b24979946c811f00cc7e680091eea3f0c13c891e807b0c3c0a84009800a3e6c0198fcd011e3f540548fb700123a8c01e84891cc900f696b87ab235600f4981400980663f340048f5f01523edc099827f099a3e247f186050e29)))) (q (q (ReplayFast.packedGroup 6 0x40c40e45bf877e0f5c248458980061624697451f87ae00a442b44ad82a64f9a250c80709550fce2de84df0a2a000c201840111e6162c1f98d2f0ba23a1a1f9c003132d0b0e0018711137d0a5e0c2929c8007000c14b84df0586128428f890907e612b228fc5bf0dee000c14b84df05864824a0686a30dde147c30b874d07e70fcc2c6474d8006482435186f70b7e5034377851f094223fa30bc4a10e9a185a2dfc4a10e9a0a5c2aa84ad0ab249bc47c44ad89421d34161926f1211128614b82c3094227342b884a10ed20a5c2df83fd08061dc42564769852e0b0c0b38992895b1da425082c30006482435186f71012275c1ff8401095a176c07387b312691da625082c30006482435182030dee0a5c20183ff080256ec40484a913ad12863b4876b0bb20a5c2df82030942000a3b5c55b052d1da614b876b124a156c3b4476b852e1bdc00185590ed61da60018cbd01ce0a5c1ff86f7080255c40c287690b7e0ff4201940d0dde149440d881109d6059c4c5476ba412503435186ef0a3e24aa3a6c74100051bde25a877500051286a0686ef0ff9000e001829709be0ffc250820512460eac4c086e10dce35f2250c2970b7a000c16189bb135a156437b8923253a0614250811a8def0a5c1618003137626b42ac86f68943175c4d9429780060a5c4d682c313761d344638567094223d44c086871226444c4a7474d80060a5c25088f50bbe26e416189bb135a47442c2894f1302563c25a85650e2a18b488f87fe8943000c14b89b300060a5c16189bb135a100c1ff84010bae128444a84b9100a231c2b3876b12464a743d9818501ce1d32402c297000626e43f4c5df0fcb1614265958e8943080c0018297135a12ec3f289230b8212823f2c003052e26b425d82c31376175c20183ff08024a743d9818501ce12ac40591a50aca14823b5c2c300060a5c4dd85d9135a159c333881f10061fa44d942978ed61f942e182c308060ffc20085df241250343a086a30dde183430584b50aaa16144028205102a0a5c2ed851f0952242440485c10ed9205610288d3115a17642e087fc852f1d042e185df0c1a182c2aa88050586275c47f85c1052d201690486a3058620144e68935197a039c47589d6900b12d4a0686ef24121a8c402851f88060ffc20085d70952508c28f4805a81a1bbc495840307fe55c40c28525103e200c4e284b50e291ff620183ff10e11f96a0686ef0ed624142e083d904061f944c789c90586277c20183ff0dce159436e87fd1262176443847fd8586277c4e485650bbe0ffc1d593712172268c89e836920a11f963a085df05861634ab2476b85861a46348874107e6163493746918e8249bc2e392cb0bf2171c42b909b040e11dc27d461989964962161c2c30c321f94161857f0d2224c4161857f0b06234430c83ff281a1d0490985390a6a268c0c48f1a8d231a4416185550ed51f96ab8853928191a4634884b50eea186238ac3fd07fe1fd2348c715102a200c3f286190d220b0c2aa83fd07fe4f0c3fa889a8fcb1c5440a8803058615541fe83ff0fea23e238ac2c30afe155438a86c912091c563488619058615fc38a93c311451c5630c85c710ae054c161855507fa100c2de84ea8d230b0c2bf869113921c5425d89d48e2b0b0c2bf8691139215542c188d110ce1ffc3c58715120a444c180895c8e2b23442e08ccb131d1a4616185550ed61a4416185830aaa22b447c871510ce1ffc40886c987fa100c36447158d2223e425d88fe8d2318642e2885702a6444c24382c30b0615541fe84030b7a13ac40a8813100621a438a87fd0fca219c10286908ffb16f449282050942271238ad405098e255230cc619000626b425c89b28c33000c4d980030c32248c16189ad07ca0eac94e853925421a1c497461980060b0c2aa8583118e26b42ee85db07fe10043f487fd223246c490884a9133a1a8c91344a188060ffc20087148587000c30c82c30942248a161c0030c320b0a250c5c50c32000c4d685dd0c1212d434384a10afa15c446389b9111a26741e784cb1366232c44a47e5916615f443346198e8218623bdd2ff0b82270230cc5dd07fa3e74305847f0c1d138e34383fd07fe118c3f484c7113d12861fe83ff10990b0e4d685dd0d0e0f941d5953d127a15f4463411b88060ffc3bd40038bbe138c2e280030aaa159430484b509960b0c250811b113e229c43d953d0b821f9443e411b8006138c2b888c10c32177c2e280030aaa182426582c31182138c2b2811b096a12841d7888d100a2224416c7dd2ae5201600388ff11ee236a250c4e30afa155446c84a1115a233443b88f7000e20b43ee94290eaf0d2446142c38bbe171400185550c12132c271857d05860c0c43b42c38bbe171400185550c12132c27185650ae2529c3ab83e528420ce416189de8eaf046c42f88a30c3324c448f89d4823724d44eb891f114d000e2ef83af1182046c3ab80030c311d5e889875706e6216208dc8c1100a1c442ef811b0eae0ddc1b9898f0b0a22f208dc0030235230627186870bbe0f941d588c0927b0ff41ff90b3110641da49bce6b0d1124be2ef83fd07fe181483a8883214d23ae1ff840109721fa425691b10ff90eae3d99329075523061fe83ff1f1a3e8c441ce6b24f5201638883af09c61a1c2ef89311106000c46d8619040617042bf88051269) (q (ReplayFast.packedGroup 6 0x235465d88610f0a22a237bc003043a243c2e582070052155426985e30b6a1bdc6cf8cd30cb21b949388629282615240d591de8def0874001802911aa15f44e8423b87ae179411d8f988c4b027c754809900590c362f28247046d08762dc821d11fe12f410e830d221a1a8c3538833106a239c8d8911f07c6189407386f68e230ea4ab946f7843a56648e288e0861b12f418644a9819a037c016421d805208742bd8577119105de2bd8176861b443440384a8843b00a410e830c8d071754275c5d312550c36186953d09d617542b6893089d754f42dc8403080215b44c7893109d64662186c5610d0508768e88cbb27fa08744a7891b10c226ec44a822f8ba2053210ec21d074e05cc2dc85550806100411782050baa0f2c18687bf030a1f6ca9281fc845f217c10e839127fa529c0668561126a179c1658232818b08749fe839307220344062822e8d934f9c06c85cd294e05ac37b46838ada277a2c4c3650c61147e05581fb227e011401644eb840a4ea20bbc56d11a100a62c4802902ed138e1be8cd487fb178c26983e5048e341411b82c3a652154a11dc513046505de001817713ce16e411d89bb0a3e24d42f385bf0d0508ee00189e70b72147c181876a82ef0b0c28f82c3047605dc94e87b307fa02ac06f824687fb13ac1fe84e32572228a275c5e307ca4b643d9929d07fa144c27188a309a633840ee44e387fa1c448d1889487fb54f494e81b9036e06c43d9842d01fe1da43a685b907fa55fc1c084e311a2263c1ba861489c71c44479898087fb0ff41ff815300aa1b9c27186db212a14dc83d44e391a2268c4c78375277105de2dc887d09c6248c1d787111262218449588b30ba60ddc0bb44e3a78621f211dc2c3060608ec264891d0b724664248d50710d908ee2dc8491233221b43ec823a89230f942f184e313020efc248898e89c71b24408883504750b0e00184e3137e0b0c4f184eb1272185c18188a889d7000c27184eb13b2164c4df83af07961e6c454876d11aa0ddc118818905e626a23cdc3cb000603bc115899722320dcc98a44eb8006138c4df83af09d624e41e5899706e64542275c4e3000626fc4cb92990dde3632271c3d90bc6000c1ff840109d624e43cd8593278622a44ec84c101de12ac405880109c627423cdc0030bc60f642758939040a1dc62018401132e466443187710f7d13ae1df8003092213aa3b8c5db13b11db6001886109d51dae49a88a70c2e1a0e3e989de89530ffc20085d3095116262c48003121e1a0c46d83f38baa0fca28fc5d50a3d1a0e47f8683000612f448746838006243c2fa883323621ecc073862511fd199e1d795728c4b0ffc20085d309550e1e25e85ec8053000c20183ff0052243c2e886250d06236c94e81850a42199c40d8387223e1c9c36e88ec8d0700a410286250006243c2e8840308021efc431919911d9199e01486250006243c2e8811a8c4b00a42c4c0030b72243a275c4eb13c506a60cf81a9085908be6788769059608ba275c683132d00a601480030b9a13ac43080d927ce529c0b586f70cce24e431289e3132e08142c4466782a61dac33346f7843e0e443b4822f23aa068c37b82ca8ed3040c07f802c8ccf100c4988911123913ae01486670ba213ac28fc2050ed113ae27591d119761db428f892305fa24523b6c87d0a3f529c28f93fc89d713ac4518683111d13ae3b685cd09d624c488994a712ba0bf44dc851f234113ae333876d0b7217442e683fd08060ffc2009113294e1dc43418981123a215c8d08153019a13ac4c547718b7223cc17e894489d713ac16584bf101e1fec8d880e709551db6333876b840a17443b4c401080616e47434667800622a43128667127208143b489e30b12265a3b4c003197647444df82fd12c5199e3128003294e199c4cb46838b7a23ca333c00308060ffc2f383e5253a0ce40c28d810a424ff440d8f6d13c5189600185d713b116261fe8403080216f437086828a3f0334259c2cb253900a6014800311aa16e400188d507fe100c25986ef29fe469441b85d10bda12f446644b38a2a1894461851f030a07041f284b28a3f000c46a85d108060ffc2c485210332147a312c00311aa17441ef84b3052e0fcc45945898806100440d876d040a147e94e88b28967000c46a85d108060ffc20085210236207c102875d1166179c68291230d46039c25988cc87bb12841ee85cb045e448c0d785ab085a18943a644a18206507a1f9c4030802081474340298ed2062c014829711b500a63b4818b0cce17441f98515005212841fe8403080216e41d78e8702ee16246938d2f039a13fc68044a1830a4a74491438b8b72572c8cc417788061004124838b1d0d00a61df818b030a00a488385cb0a3e24c2014c185031600a49e184a080530efc0bb804d1262087c1eb8028894306140c583bf07ce06342e884a10ff624c449085cb24c24684066802d0ee21dac2fa477188060ffc419881929fe1bbc1bc940689430ffc20080e70ee20d4c45189d5097e12842fa4771803a01f40bf83fd07fe3e3427f8fa08ed7248c9e184c910f91da633383ff0806174429091a5106e3d8a30bc6170f65199e1f98003121e278c3b489390ff217640c58667137e208c3cd93c31152089c07789d88ed3000c2f383e509220f044b185bf05fe26fa3a6c1dd25711bde2d586248c2f) (ReplayFast.packedGroup 6 0x16e440484c91109204601484c92ab64b1441a8c9b0f16447c3d792ff226a365c407c0b502a61b4c34a914b0a1b163c28647fd99ca2fe21a1c02917f2054441a878b0f5e261405a914b17f9043601483430ffa2bf46478bbd18c20f2c08687db2232342c64e47fd80520c0c3fe480b86d634723fec02906861ff23ffd43118951ff609585b9106a447c8cc8c4a82570544643411d908e0474095951086870d0c3e947fb860230023e9cafd18c21f4c600947922262da23e9c30100510d0e01487fd0ffe202c88985d500521f4c01485b91016081c2ea83d5139e1fec0a6834317c1202e2ea880b077a16e426485f3106a447c8c08808901717543e985b90baa053459084c90be620d43c58ccb17ad20268cc8b3e8fff00a455285b90992556c41a936717251ff601487cd0ffa444c3ff47fd8ffa17542dc9563166213242f988350f16332c60647cd85f62e121a1c5d5099205341df87cd05320d0c07391c9100b1a5467a480184ce0b7c0738d6a8fff1754ab1814d17911ff6ab18ac68ff7062426488be830f061c26491548ff315ecaac47d58af651523e9c14d156d1f365eb87bf8b72569c7f447b7a33230323d4c5750db64d0c9ae477187c256a4119819d06311d5e37786a306fa18e2200c3d306f2273a0c1c7cd242100a60c18a230eae299c01489fd08021dc450844018306288c3ab8a670f5210023b6c01509b91d5e0c18a230802121c508874124121db451a869b0eae3ad23b6d3630803100453e85d314e910060c18a23080229f43b68a11090e299c3d4d29d0f661f5417f8a348f37447c316476d8306288c3b68a67005227f43b8d47914a51db62008a7d26c6100453e8a350d363ad43a092090eaf3f5c9f882b31ec1070e0a581c28e2b0ddc124440194ea100418e91131469167e9af91a928c9070e03f81c28803294c50885b914ea0fce886833fa2fe20d218ec4bd2af5060e1f9859f080229f418e818326c6299a18eca110e2a299c17c8a4514ea0f2c2cf831d045608a4032818507760a94452833f01ea1bbc1ff87dd07d20d241b193f914b90c761dd879522321e2c88f87db25fe44d41f4831d14a50cfe2cf829907c60f2c11580e705ca20ac12e8a5d067e294a38ac59f0e821c549be8a448e2b28442e0868313fa1c543ca878b1996294a341c741269910062cf840122262842200c59f0b720a94452840114ce0f2c45c9103045629d403285b9221a03d41ff883488031a0c52285b90b3e0ef48c08835080217ca38ad20f14e90ffe3c583fe8d0729d433fc3d1097a03e4abc459f946a167c33f46678fb620cc43183e91ec61c4ca9d459f8cce28d434d868314fa17542cf46838b8e426c3a092cb09123f5a2cfc59f1469199e51a86670cff0bfc5334667942228d42e08a53297629e42e4915910da443c66589fd0cce29f42ef87411789199e8ac886d0fb217048868a748c83044c752459faaf610062618a6e87ff000c1dd85c125fe084c0a1803925590fce2ed8a748307294c1d7837328861f6c3ee91190f86447c1e083b50dba48bc34a80e31d5a054c53a8329241e092c5228299059100a601482f9148900a619c81830bce44dc52e87b300524a720c1c5c1294e28420b8c41928e500a601481712ae60ea452941718fba447c8cc8a5280530db401486310dba3162014c079033a1da407f8107030600a433387dd06da447c0b883c7265a1fcc8b7917318ba318434a80b50b0a22aa0b8c7f323322cfc216817122ce4ff464f4183907e1f8c1a49573074e05dc21694ec82ef0be459840298ba617c4a3285f30aaa15dc25a8c95048617242098419262d000e00183f30ac215dc4e683f30aaa060c0bb87a9000615ec1f2859f005216ec1ff84010c82174c33f91cf0be6039c41f92170fc61d5c463467f800612f4320c00307e615ec0c183e5284223320bbc00307e6060c1f2817689d719fc3b8440389460ff20c1c18300061c540148183000616ec1018403080213ac743459f8b3e00a400185bb0406100c20086411d0e17442e98683196a275a341c003005216ec2018401040619043418e868c83167c0c180030c8232d438ac5771249190632080030aee2732320c5610005167e01480030b76080c2cf85d30c82562a2cfc3f3000615ec46643f3800600a42dd84030802080c74383f30bea20e440187150006174c4e243f38006174c26189c4830700a400185bb07e6000c2ea80290b76080c20184010eda0eec2cf87b70c821e444368835226a17cc0c18003098627223b6c0290406100420180030b7617543db886d0eda1e6c36991348edb000c2ea81530ed91e6e01483bb0052080c2008403000616ec2ea87b710da4dfc01480030b76175420084030406167c3c88213016a15542868641106a17cc25a91fe8ef71c340024177a84205da3b8d1c1087201f4984476d8052080c20184010ef51dae1d6948a8def0eb40cc85d9046114a61ef86f90e7d0a5e1e5932c82370c241b493a4800700a4001829707ca046c4f3942111aa51e44cb42c39a0a134c2f382c32611046e00189d902360a5e00186f68237175c14b80290b82100420182030f7e218c1dd852902361c14393452980521704101840307fe100429446f7927200a42e082030ee108760af837522c100a610e80030dee278c014857113a11bde001821d121e00a437b89e70ad2))) (q (ReplayFast.packedGroup 6 0x423a487c90f0bd213324b9c4830589243e39b837f2226243a4aec72d0a9d243e4ae890e837b06f427c495d8af625724b6d2fd0a910cbe1eb85e5041208cc19780b10a5d16ae2d085ab093525ae2d8895492d355f47e084e71f21258e4b090db0d6e43824b0c6b30d7a43724aec2fb12b903c607680f115412576562856b1581256690088d492ab53341d2491d9412295c532811b14951cae9e5872a8e6f1b1c48e8736924b24947e74953939620344c243338e2e0ccc38f4217842e44324a7c1131d2e248e4a789231749253e07780f116fd25362d18cea9237246c95047378bd23694a6244a389461cda49ec72d1279252e269854901024a3a4a2c59b28c9250e33a854e927f15dc2b68b58927b1a4c2514939a6e624d68d4910c92631d143b7492f949a12dc52740dd89a6037208ec5bb023924ae2dd85b716a1249621f8faa924703b460e40dd8b0203743d9492198fe2d34a478c4481bb069c2f280dd2501247e328868891c314d4470491d899217a426694f4923714e494e48ff8bd2164447f4915906a20fc3f188ac921f05f47778fad098a1502484c20b28792416025805503f523fe0be857901263bba465c8cb019e00b2049c093141e27ec0af8a5091f30ebc33348f78baa174c50f40918532024247ac3cb294923cea8189f491db0ddca6c48eb8baa543a473c66d0c921992470cd0526524c22319c8e70c662382473c63306ee0dcc56548e195b20dd461c48db8dba1b6c62448d98b463ca22b7c9f9149e15bc53948d58d3e1a7404148cb919600b23cfc2990581125624a879f0931234e84183992b7241d2331c3e10cc515be0b1856e91a3411c701844120a92336a1b8692919726bc92646d1a3ae4ca48c844d989b21b42464c83f0fc6529245ec1ab1179231e2bd856d15e5230e2f283e1224608cc0d8831891831a8c377866a917b068401648b3834205ac0fe48ab86ce571a454c07d005922269a3928e901309ac14547ff803a00440bf47fdaa3e511c57e47cd8ae21b7c38f41c383860b923d8c7490f611ede3768ee6825700a43ff812b0f6e1a0c3e647fb87b64f223e6c30111551ede09593630f6e04ac3ff802906061f345d4911316a61fec3ca8c870bb603bca27822718d20614a63826706fa10444b8839323191fee88f917318951f3618195a90bc20f8411981090596027c4528b53196252cc3e686950d3e1a1c75a8689024e375a3e6c30319011ede4548028825700a43db87fb0f6e1ff409580290f6e222417d830117911ede09587ff00521edc17d88e3186d1ede889812b0ffe00a43db889b077a20223dbc0290ffe04ac44d85b909921f342ea85f3106620d488c911f1b321eda456c3af2922510a095c029060604aa455c30317d522a617d83031841229e1d98212914b21f419c48a38c424bea44fc6951d6d226e1de917a912b1064287488f8b0a563a444d3db0ffd21f61e094ee90e3529c19c47fd8b7200a43fe887f10e2506c41a911f23322f5a43dd3cf0b69202626485b91012460441a81510be617545db48098b722c3c8df880890ef1d2430d48718ba60c745904859ab4e21fa095cc8f00522164647802922262d4c625917310da1f64095485997d60534423c5d3190d2116434830927a120c61dc859e903f0f64371462f8c5218bcaa940cb8b8e032a3ffc7ff02191db613b92a080131db420e40038006002240ac00310611d4e0018844801f000c007474580061d1230dc0030c351d2600187528687000c3a4410d821a00a41a18ae7102a207c1808ab6903f48243a0940d0d5621c240ac34300520bec5634343902a0d0c086884710b2207a439c37929560e4c4b8487187aa0ef4439829906f234d438086890d9a0e9400086bd1b35219e343871c90b31d049be802928f233945eb484da232537240fc10d109a1d0401487cd103e1902426c5c5041217841eb8cbd2ae2360468d80b11a321d04305858d0b8a4824a0686fd0b6a13ec27892a909de51ca423c10d00521d04180925d16410d0e40a834316a5208e34a94b2902b04343488814903f03b40778c2e902b00a48898814903b192c49b481b9f3a18147c8481586022faa3e9c5c1199504363e9810d0fff0c0c014410d8ffe04340148c870ba612fc40d881517d60a6462583b5100a517240dc02905f6308240ac5d302991ffe08680290ffe0c0c57347ff821a00a440a8303190e054441a878b0ffd20561818b528c27174c5b04343a8f2312a086c10d07ae0d0c57e85e70c262da42df929d25b2327c2c585750db610044e78c610dce47e40b18f128c2751e46304343821a00a430985e70686132440a8a910b7e2bd457c951f0ba6048c56a4815903620462e98af486870d0c3d6c3bf0f664a748d185cd0f590d0e0148343077a20544089181106a05421a1c02909921ff42e98151029a20d459090350f1618d428d955725fe1a545fe86d302a614341a147fd8ffa2d8240dc4c90b7233942f99575156d184e086881b158e207454885e707ae4b641df80291a3636041808013004655fc3098ab6903b00a41dd84c90b722bd42e9910d01e21a9c31a859f106620d434a8af923621e2c25787af08d602d48a5481b8bce0f5c40d85bf19ae346a40dc029102a16e440885d3097e054428d8833106a46c43c5911f28621ebc6cb87b70d4e317405a869501e2452c23584ae902b) (q (ReplayFast.packedGroup 6 0x47ec0184cd79c4e54a42248e1699a752fc8394ccd84fe00c409b4ccb91de1bb2650c1c919413326008817893af1ab44eb448b861e05b49c942ab9212104a153c2a905560a9c72a8f8309163d3a655c4131935328e0509138993f15949ab4763a422060ca1987950e0a327a1c2c3850ec532862b487fc993f1f0c10e480b878e202a64ec4b92b411f1e44c87c717f1219e2b288668a534b0c2944c9b892e126420c8471005932560d68ad899230df41ae4c878bb2176c64e4c6d816a2be243ec2c5058e09641cd801684332f145a940d7878221f406b821915f205ac08241a9835207e25fcc3b329352f16aa88107033a068c0638af897830d94a644bb781422eda5a9c74316a52ede658837d04ce247a5b5c09500592d4e2f383e529452b9e0b38ae695f3028409b4aed86e61dca573c6df11752b661be946a92b745aca22434386861d9c4ad41db832a076c6664acb86da1bda120c4d10ab613b211fc23f04821f42078c0f1158603bc54b4ab7876a0eec542400d89a20032412c4d30afe170c2f088252b52042446181dd230e1d3253ecfed051529e62eb93fa8bcb0be417a8aae848f17941234a758776456a537d4e92ad528ee51d843094cf09dc39f4a5d85fe0c0c4f64709800a45e47e087091f95294e35c8fc8948b477c94295169477472c51d4a3f8b4a35a49934a3b8cf6475c17446918e8250342ef82070b8e426c3488e57259611dca014a3582862052511c37313e128469dd883283bf077c6654a0f8e961654aac475b8dea1d6a4fec5b92941279e2dc89e093bb0de44ee4877a5421bbc35e9504884f109421388768e970f3c37a874a93c70efc9ac41df82be077a1eecc650842318a13ac18d03162e5a068c4a107ba03fc13a874d03ba0e4c068842d036a4e4a4f0c5d12a651cde39b8ca093bf0bfc5b549dd87b22004a3e49d98e8643ca4ebd1ef1a09275642087431a25274e2b1824893a30f44acb4715898617d20e7c5d50e29043e1d685bb0baa0f2c0e785f10492043ca90485b897a216a4e6c4c92831272e4a38fe8939348a441a4999933217d23b2c3c706d633e21a6c26727f20d640c290c30699076e3a28764820b0404082802c83ab0bfc58b41cf875a076c0e794430f1207549de41dba20a0eb40e781db2885271617f8b1493874d0c8cc49c18aee17b22f7c5d30bdd26fe2648491892256624dec5d3106126ee3f7861a937315ec2b68ab48a93252c9738548936726cc16a82d31d7126de7d982d31ed126ce81782d11d9507362bd85770ada2bb2087c1cd021d1bde1e786f6839f16ec0e749ab899226aa39bc3030e6d258635f896091c313246d245378a6e238210ec3b3043915762ab942e863b174c18e44078aba101a449c07b02551916322889293630eb47b949ad875a4e8a4d5c5d5239108c61e5823093530dbca5a47a3807e1e8a38ac3af0b7215ec38a49a38b760eb4124476b86d61daa4cfc15f24751f5607c87d48eff12f45a7400f8efe003a4cec5d30baa2e9242dc57b06ee216a123c24704651cde17d830117810fae0938dcc81a70eec109407b8e6e034c9be873701a6238c03d91150e6d0b0e0dc86ff058501ee1f5873701a60f5403d83bd0bd2178c979867d133e369426686d11a5a50b44ce809087d70fac39b80d30b9208242698299077a34a42b7c471133e52141fe43eb80f61cdc0698579077a15bc2e984bd222616e42f8883523020faa4aac6750a9123fe2ea859e8ec3039c0c28760865f017c0e58ce281a71cdc92e80d30e6e0ef44aa80d322261cdc03d85e906fe551c47f85c92892369408984cd065e3eb24aac3ef07ae044a069c737077a4edc06989a287d7281c0918a0e81a701ec39b837f222623fc7cc80d304f609e41f591b90bd2178c691942d127a105c6d284cd11a626a2069c737077a4edc39b83bd12aa034a4d4ca3f14d619fc50e49558e6e01ec2f4837f2a8e444c7cc88f71b4a133474b8f69066a0b444aa8a0502be28e24d3c2d12055268e9d9873692ab28e450b94331475199633686648cfb0ef414c9485231a0f5492f8f59134619f413994c312aa020a4d0d295198919be2e484170a1510be337842e80f71cdc03d925c92ab0a746ad490fa25e5602176d33105d91a2e1bf828e80f71cdc48788e300f50c4e2f1872d0aa501ee39b91150bc61cdc48783d505320ef44d08313041a16c4105868b00f60384396802d260e32a40908ce7085201e42a94313877a02441ea89a10bc60a644aa918d290a24f433582eb0626268c4ce86d10aa5268e7ac82691195268614c94851185267e8c6893c933b01e48e949978db62e42005c1ad0015168632594988a67168429949958b4616842a549938bc6489a4c8c1211d99263e75b9560921f1cdc1de890f01a5263635b8fb29313134c4c589890145262e02580470a152626039807726f5261614789839cd6247a4c0d199164906ce8eb934706b900f60d9803c923f0a3c48f828692ff0a3c4bcd339050d243e2f484cd0e6e0dfc152890f0992044c90c84f9050a09e413f80451f5e028c35e80771f62123c4bc490f921e1cdc1f585e51f3208cc6c094492512396a4bdcea10242376a4bcce971ed23d547cf95831f1d243e2f484cd0e6e0fac1bf890f2892044c2f292d91b02028c72d497588ae3322487c90f09a61cdc1bf921909f20384051807300ee) (ReplayFast.packedGroup 6 0x199e25e84c3175911a617c82f516e1063e25e8ba4807b0bb45be85d512ce00f423481191a1a0a940c783bd1d4e300c6a98b250776167c60587a7181a15840ca418f88d20bb45be85d512ce00f40e48c05079616e41d786670b3e44646059103045601940c78c0d0ac2552c6778191049220d460183630f16205405081a91649063e0328c0b075e259c0e4888d180655cc1b6818f0fba18c43c586d3102a367c59247a78b9216ec1768b7d0baa00f42c084d3180e29d42bb87a688d30bb45be85d5147224c45df88930ac2444c59285bb101e20d441c878b223e200c26495570f5e4bfc9ae8d970da602d40a98c0b0d2a51cc2068c070d0e049c234493185da2df42ea803d05fa30141dc859f181632ec592941d0aee301a2b5c56b0bdd06561e785d50b7217c4a909455106a06543c583ff014a1eba3a9c93128d117be2dc959909864dd2231c9470be1108e0328a35042109b605283fe839f0bfc5e341bb83321d2a0aec3ad271905562b1815c807b2aec1768b7d007a30344e581bb177d03d607a815483772aec0e783bd05da2df44c093b7180500f655d857b039e0bb45be85d50a2a16e47f489cb2ab220d441c8bbf18061e2c88f8803077a224c06d93c3164a254c97f8d97226a302c0a986950d321a5c36986d50b9200f48da82c7180e30242068419135e130c343846308d20de40dd826d0846072c0eb87531e59073e55d82ed16fa073c602415d8bde52ba0aac15502ba1d1494645efa39a17ba4c0c18b0af6283a0e7c3cb039d21de17f8aa890230bfc5894465924628f2176c465253a21dc1768c05196a30340f18c030dea06142b08c090ba612f42dc85ed1066206464f8c06901f15842f78c0888cb0bb443b8465157630149e18b25181212f42e985e90af6556c41a878b223e566496286352aae1ebc97f8bbf18161a5436980b502a6259475883790d9d201e1de94aa88cb0bb451c85e90b72132455d857b2ab626fc41a8bbf0f16447c03d911313024d746cb9135077608443d7880f18150bb61768465253a1ecc0c280e703c654f443b86c9100e226ca9e929d0f661b240c280e703c636142dd8db30d4e12f417a8bd7179a2f442b086f514222702403cc4b1872311c59b85d10ac21bd435384bd0b7656da176c46505da4a740c287b301ce17a49e18807077a259459f89e715a2204425e918315a64edc4eb49e785da201c1de93b705da11943d980e7253a06149e18807077a259459f85e90f06332c4eb858b2a3e52347b582d318ba315c61f84bd0dea279a59fca8516762cfc2e986a7097a16e42bd85ed10664edc9dd86f5166925963d980ff0bce0f94a1482470f0652cc04e82570d3e24dc145480785da11949e187b301fe039c94e85e91b0a36746c18d9b0b92275c0da80d5083216ec6ee85d3097a201c31a846b12c937765e98c592b3246a44f049d78b924a742f383e5199618dc367846f13ae373631494869b37360c2f4817d0b16366a6cec46505da179c3d980e71b064f0c6c285bb041236748fa846b1b66201e2e986a7097a443440384ae9b670bd45e94d9da78636142f4817d0b22366ea4682f517a9360e17a8aaa93cf279c2b18a108d9f179c1f285c90a1a18da176c46510ee17a456686cf22262cdc2dd8c47221a20d41769113166e179c1048743258a349468392152542312412b868f28b217242da84a109ae1da446542eda2262cdc2f383e504121d0c962921505da3122232c87708ca360c17d889b149523ee2e88b150ac2132447d4d8585ea2c52381c301179d1b3e17a8bce862b1b3c18a44659b06444c17d89f10b72281c44985630ba227844a98833106a20e452888190f16447c40192ff0f5e44d46cb8153016a1b4c34a9473081a293c526892f0842118c23281cb0e06149a6c1c2fb1afb28a418e8a4e9aeb506c6234d6b829a2c526b2c28f00664a226b1d4492ad524be49784c5097e313a275c4eb261e34126aec2f5150112662e4878b223e4bfc3d791351b2e054c05a86d30d2a143424c49bd969e2c644de8b50913f1ebc6cb80b5113d356e17a8a029ab3130cabd4d2f94c605345f34857ab32280a11dc5cd10ae08ec10f49c18ba612dc4e048779a5e0be443b81e30f664a746018783181203fc1658d590d922c926acc5bb075a443417f883f177e1f8c92b8363291521de17c8877164a354e8898d0c90ef0be455d85bb1812174c25e910d106e1d641bb83e70bd21d0c43b86349a470db46914d518832105c20142a387860a8a6a3c5e916a5351618e8aa89a7b12f45af42b98af60ae269dc09d027d34e62b0856d16c934de2b5871485db47d423782ec902317444084d2f85f20c0c51c4d27912628a2691c6f52aa9347e206842108c5347625e86a70dea56da1a1c05f0685346628e8faa9a27163c7e24d0d977e0c746044d0985fe2f4a681c1531d5917be25f85ee93a717441e383af0b720dac4e94d018dda0134023813699ff155438f42a384120f9490a92a10f660a8c94e4cf98dba1c6c42888531032447ca334cf587a24e1a157c30907621f7415787c3299133c689d87cf1a9906a69fe81730351212642482e69253172449442af8fb61f743e8911f055d33ae954861d232d338e34a8d9c998717346614cdf845208ac66ec0f500ca0ffa006c5bd0019071e00a8011038d336e1e183a485470a8ca30403180f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56ca2a41d58aaa082c4958059031e17542f8883322320754594920f169d07561058555125601640c785d50be217a459b8b510dbe20dc3ac88350f1615541a88920831f24ac5c581d50f1620d40c743518b0e1a1c38f871706c60da43778b43035a4fe20c7c99d031e17b2105c55504160d441e1c3cb0baa0f0c1b989a2878707a42db82ff163d0d4610580590aaa0ce612482cb0bea13b42618bae859720d43c5948f05fe2dda124c05905fe2bfa105c55504160f2c2ea89c50b7650442f89521106a01943c591052a86050c01c80a505fe25043a9420b80b22c0c5c88931041634dc5c6420b906a1e2c636954283d30f2c2ea83a92a4209240c28365039d0756583948f174d073e4088ad903a9042e0c0820b0a090166085929d033a179c1f292d90f66078c65a81cf00b2090c10485e903d229442d782cb067249cc8a58ceb1a0a442451f42cb8b5e05d420c850f194a133499e41e9a53a073c2e483e50bce016410485e903d20b2c6ab8d810b6a13c427784cd20050b2e085929d03d2179c1f2913d039e2cfc65a80590f66078c2e485e90672133420c82cb221234d493886a115750b2e68282e312fd042e0e780590bce0f9412180dd0215090e9fe88711b01042e02c88e10215069675b91c28347327c516410b82161b1c1e18059253a0f9410483511af5042e36383c3039e0f94085929d041206940d183511a6a0e94938829f04862254165410b80b204ac36385b90ba2073c2aa87b30bda042408588330486206494e86ef0b9206140d282cb0a4634d420c84cf24e214425a3c1a529051b1e36392a094a317242da84711251283e3ad8b46908b16e42e88927140d1f1e1b486f510cd0fa615a905880b30fa4ae081e3039e037402c8c1705ea2f8202cd5c105da073c1f4929d0f6603fc165809b07ca179c96c824301ba067406284130832016412583690f8e283c1d986dd108a4f7a3e3c1cf07d20374ae08bc9185e174c6ac8c288f1b174449343e98ba24a743d980ff0596026c1f285e725b25704176819d082616e409f84b5124d073e2f481cf253a06741f285e725b254f410486c90b9a21c46ab84a90b6a46849e78d8c845f054c48841cf87d2073c3c6822f17d22fac5ea422f839e0fa43c68a51045e04ac65a87c716a108be0e783e90f1a08bc528ca5114ca2fae65a8945871604aa48bd2290fb91e361f481cf0c270c0c2aec2ff14650fa60e7855d122e0fa430984eda91e1e2c41a856d09d90fa648b81cf06060fa2276c94509d90fa61d689bd291e1e343c587c50fba0dcc1f4838917f126f617f8a28922f157465a89bd039e215e18182ff140515760e78857025615749f4883490af16dc0e78d3910ae04aa47dc6df17d51f1ea0d8c848c2732d45258d75179d0e1e1be93f8839f5704a9e861311f6073c3e38bfd05ea30ca0e7c8fb0b76184c3d9929d030a039cae082ed2a7a078c0e78387183d073eae082f9039d23ee30995c105da54f41c58b648c27570417694bb0b6e1ecc07f929d0596026c0ce83e50bce4b64ae082ed2a7a104c309475b8ac21d6a42bc9170ba217b441a911f10ae048c47d4beb86d2353248bc4c92a991f1e2b085d1122e078c3e382ed0eb62f7c2f78c6e922f4a743d980ff0596026c0ce87c705da059c2b683d70bce4b6420982ed1222166c6c181228eb70da43ad484786d24e9a309c61326e621b43ec8d831b391f1e0509551020e068c0ce8413026d155e2ab8916870f0e1c2e88846870f546c3e38387190a347463347c785ea2faa1c3c7c71132204c41b838718c91f1e18483690f8d184e2e8861290230be44084d9d8bda482c2ab8b5a9b37570417646c58d8a53ea6c2c4c9097a28c26c1c4b5027d12ae2ce84aa9ad31584a864d0d9a1a2dc26a9caff19762dc2211c86310da446488784229aa31e2c11f4d1589864f4a211c229047f4464102822b047e108a3a8ca2d0b724262352c695000211e2233c6bd1f9d056e41a878b2a8a02fcaa4815b0172076c23344b18d4a12c2136c3cb0776175410285f12822548441a80650f161d4413682129a1b0c745d24467906a1e2c41c884b10061a1c23395c525b5327e18e8a6290630c74418480d8baa17c441a82050776167c3a8880c96272bfc1dd8b130b3d300e2b68b1e976b0c745394b7d89de11e225fc4bf01de23aa5b5ca7510692cfe0f6929c964b001478e851d1f3d2c4e2e98b74820344345da40b3853e040423880c90165097e0308d1504bd2b4e35586fb0cd528fe69a86a093cb4884a7949c193822a52164c48d05912246a4088348b4b169451f8d691122279255dd59f0a2128d622390b29373168c9d0430d8bd213344708fb8836f041c1f093c1036e06c41868413066923be1db85bb0421231e477929c8e971bbc9e641c3873e070a2f5c4d304121724694846f1aa115e604084ea866b0a7c92642b98af226e4463941b057103c607883348b2b33bc0cc911910664dbcaa585950bd61d2a508c5b913a1283e17a8b209403356457544638baa118a4f3c09b16d5275e4df8a0093830c74550480d87761754a2a95210be2203421149af8776167a418cc8510622f9a4c0c56d16ed259e09d9377027d24c62dd85b716190ffeacc8afe81e716ec1e885d52a4251542f8806501e620d488f83fe902b19fc5a743ffa2b20ffa407c217169d1e9e90784bd2829) (ReplayFast.packedGroup 6 0x22f49c143b1876215b44df422f824617342cd822f220d0ec62028059098a28741d88a4c898b10142b68003098a01642b085d50bdd158650c85ef0b36155e98f8910898b15b402c84c5077223fc1e144c58aae16dc2628999080a01642b085d5024635aa2b0c4c51332275a2abc40500b2155c2b083b711fe286400f8a1e8ac3281c00f8a0c8aaf16dc5058a1d149a0edc0b384f087870f0c5c6446988d20adc73644699cb24012202c003103e000c2028469127e155436e8d9502a6148e1bf93ae88d310142b6831d18ad101600183d90dc616e4001846900b210149ef886d0fb2148c9ef886b109621a43ac86dd0d36155c1e1440588d2000c1bf83d907de0e4c66a83b90b7207242b085d5080a20342cf83cf187d15862dc80592b3221b43ec947f171d155e34384c30e2e230436145238baa17c2282ccd507264eda278c5d5112217c225bc167108d11a6001881f08d1122e40f800288d316e4001805908d212dc2ea848b09db0cfc2f8448b80b2000c23484b70baa16e42458b651a7a249a245c059000611a425b85d50916048c25e8b60891701640018469096e13b41bd80a10baa16e44938557096a054c245813e89db16e43c684bd141d12de25b8bb90eb62e749a693b706fe4f1c17a8b82896f13b458785d10bde2c22245c50703f111a62dc84690baa122c65785f0891716e459e83b926be21b43ec947f167511a65818b93172217448c18463897a2e3a202cb3d0ad62ce21e1cb0929762eba0a6c5d502990ec62ea83b10b3d0d3636f836919e10b2e5b6801f16e9068e0d691388007000c0d182cb00b22dc42ea8bcf13921d420d1c05900060b2c0d189470b7221fc4ce8d2e85970c0c17f800300b22854ae48a2884170e2c5c841db91ee55ea001c00310c2076c2dc820b179e2f9c49c8be88417000c43081db00b2267441841db80061ddc1ca93e702d6529c06c88610b9a01640ed83cb0b72082c073810511d612d409f8095275a045a105d24d005a025409b41db80b2000c9f3816b294e0364234810515f1063e3379271259d000e0018059133a063c2dd820b03b60cfc2f9420b979e0c74623418f80062c6402c818f160d056e050800f86fa099c48f86ab02b5000e00780030416175407383cb045616ec88c87db2a220bfca528249897a2f4a0cfc19f0915082e007800300b211a42dd80e700b20bfc5b68b750ba644344198837107e0b2c8d887590fc61c445b7888d16e62de41b98c9d0eae219a0adc6fd0c71047618e8b8e801f003c12440a5a6e62d22007c5d50006039c1e5822b22321f6ca5289c4800701642f48003001e02940ad811d145a2f9c6c280ef099a3a5a08ec059133a082ca0d81a2814b003c58c831d169d003e00188570b76003c1e5811d05fe28c40528a2886730c0c501420b939a298a0adcb71174a506c50d41018202306c907879327bd04062dd85d502b612dc080891883d327242f941d586120da49cc41018aee306a001c1d5000604042bb8be4820304042ea800303b655ea0eac1d50b7604042ea85f1106a447c00181e922e62f3a0f4c1d50b76118c08041db898612f463e40f781ee065ca0741d580062c64080818f8baa1dfcabd4159a2761f3c3e34101800601646864065841a2942001c065000604040ac855505fe17242b081cf0aee063a0e7c5bb17a62f5c88684d316d5063e2dd8bef122a44320acc06505fe16e458a81cf221a2c72052c8c922190196124800f85fe16ec02c818f09e1000e080800303aa137c00785bb1021003e2ea81c9282210142f88065106a1e2c17f800f03d24414aa182f902ca0564052893b0ea5000e080800303a900e625e8b1c800716e426f85d50be220fc3f188350f160f2ca9081852822072417f800f03d21c44882954302ca0294a34876f00062b644a4400f80ca27144a091052a8600e40a18169014a003a0eac0590cce17d417f818f906a447c02c93df16d9056e1e880f9096e23aa080c15b020224ac02c818f03b62e9a0c7c56d1256063c0ea81db983e085c64241d58baa17c441a878b03aa523c01e8217188d07564078b2882b70404a85810102b624ac02c818f0baa17c441a878b04163124453949f02b204645f480bf190a12f405c81d512421a1c05081db18ce099ca1d837d12f20ba20edc9b50baa17c441b87591072200c419911906d233bc45f871d191606140ed86ef1076153a0adc101125601640c785d50be220d43c5820b03aa523c5e785d50be220d43c5948f188e25f408c8c450672312c0ad8c951871056e25e85d502b617c219ccc45188e145426881bb084228ec61c90bd06fa0b7a105c10100b22c1c5a885d5224a20d441b87590f1620cc88c8b3707c6248436f86870f9a1c5c1b183690dde0d345a141018202075410585bb06720bfc2768bf7221a0be4419883f178e44643f191030e22061456c8bde86730ce417f856d17a90ce61d685bb079617544d195210be20d8c0c288350f164bb4108420b8202082c17f8c02839f20cc41f91190fc6440c3888185039d082e1e189c48203082c02c83391262092416584ed020113c68868b74867315b45c8420b80b20ce4105446988d2277a19cc05906710d4617c803c84170bfc5b641d58aaa082c4958059031e17542f888350f1607541a88c6d114d0d462aa85d50be220d43c58bcf18da55120adc8bf079e)) (q (ReplayFast.packedGroup 6 0x24c15c89bf1569082e14c83bd229a0e8c4ac41d18d8e000a079c1d10bde4f0c32982ed007a03cc581867f167503ce2dc81c90416126408c857b258a0e7c5c7898701e50e7e2f183bb0ba612f418e910d0d4e085ca2e955716da20cc41a8b910d2a1b4c1de80db23621e2c2e484d32abe0b1c1d194b325fe2e344668a7504b20e7c69481530d0e21f449e84d908d651cc33584af120e257c91689a68933167c5c9420b839217a428a856313a2559ca15820b106a20e42e4878b223e126440192ff0f5e44d46cb84b502a602d43698695171e2e34286849b0d0e347a329c6530b7207442f793c30af60dd49ef86dd10d221b43ac87d90e3e51fc3438b568d931efc5854653a8f207422f7c1d10bde0bb432085ef03a20bb41c58893025608eca3c8d5b140917be329803d03a20bec50c85ef1396349a363c07b1289194e0e885bf8b7e190626484e48b7f16e42bd93df10da1f647f4947f143d139644293de83a313940e882ed0b7e19041f9896515ea007c577464189ca01ec0e88641099216e409585d1124e0bb2320c5bf03a20bb4272807b02560ef43ad93b713e507462df85b90c8200f49ef886d03a22b0a320c5bf0b72190454c867f15a119069ef886d0fb24434550910d0baa17cc2618aea8b7f4e04272c65305da179c00185e909ca08ec2df858b0dce547c36e8fc089cb19040018ab70ca60bb436384e504061b24559801f15611b261f99599052a0c74431935315ea50a456e46c78d8e000c17d89ec8d8f0c7400184e50ccf33944fc4653800618e432083d10b72194c27293c32b8603c447546538c72190400186670baa194c5004667800619fc5594653909a483a320c0031a8a2b0a31cc003138117c607886408bdf284450c45ed8b7227a442c8a8c8b6f27e400f89f68b3f0f4456a87d518b115de33b835c837f01cc0df456ba22628b22afc8bd27ba00b2272cd5d1505108e03e813687e70e2c6cd426d8b1e0d4211fd5c914fd057641a878b220a20cc88c9103223e0f2c1d685d50b76057489a826d09ca08fa136c5bb04d90d462e480b30f16447c8c08d2514ea135c44f939123ed0cfea7286a9002d05761d98835296e20fa03fc1ad1945016619f80590006238c03f41018e5a153203fc10102ba31142ea855f0b7601fc0e48119075a0f2c2cf826d11f2108c88c913522061c4c4ad823e82bb04042af85bb02ba0fcc63e415d8abe0f2c1b980a102b904060018bc50abe16ec5d6910d106a447c8b98b8c80b301642af833f00064e04080835118890406ae4810089db35443ee4101820231f202cc00327020cfc00184ed00b200f417c8ba289db0cfc2f48b53174615ac5c0433f867e000c47185ed0aee157c03f811909da16dc2f7897d032a30e22f7c55f0b7601fc08c826c8b6f16dc19f44ed89da17b6001833f11c615dc001833f178a157c2f68bb7098617d441f87e317160d245c445ed80060cfc5e2855f0b7616dc00f86dd174a16245cd45b7976e000a19fc003270215dc2af81191a8e0cfc2db84ed007a25f407944ed8abe16ec2bb85d509d90cfe2bb8715106a447c19f917317150cfe19f83508b6f16ec2ea85f1107e1f8c1d6944306e60d422b6c0c7013604fa2b5c3c90ac3245ca52455f8abe4e04001455f8006444c2af856b0b7215845a7456b966e157e2af95c90abe15ac2f48b5305f22c022b5c5b900062f145858561ab4e44322afc55f00060d44115c5d5079616e445c822b01ce0a6459d910d107e1f8c204882b06da2cd22afc00300b22c0a032c0651251090e364824284bf00d412f44918b92326a245c5c9195511fe1ed92f0880b175c64e43ff8b7a4e9a1d8c3a917810c561d48aec839b0734a3a423b877e08ea165c5d5190d08e601e8c0e80ff0a9403f414f829e0c52117c3e31001073e08c894e82db11fc3294059978a0bb201cc38b16d9000e01c80030b76172403f816d00b22fbc5f9910d09a616045b5405982da01642ea80030b76130c2f98835223e466401c85c9000601fc0e7858117ad05b603f816d07162f420b6c003077601642ea85bb007201fc261855f047218d4aab84f1106a20e434a86d302a61e2c40187af016a51cc206892717a610843fa405980fe01641658b72800701fc001803919760f9c02c8d53162a17542dc93df10da1f642f885771635048e1b483092872513a03fc16d024601fc2ea89cd0baa3694abd416d800601fc2ea837f0142048c2dd816d096a04fc09e80b501ce55143c4878b223220d411385f1030a36420b6c5bb0baa17cc41a878b11de55140a980b503f21d8409b4123800601fc2ea803919763454abd407f80fe000c01c8cbb00b2048c0b68ce5143905b626185770921048e584857713ad01fe0018039197601641bf80a10b72048c14882870cee1a243258e612b9e08bc41a83b1040207fc0b6807f08250ec62aa85810be217d42e884c3176108be2dc878b223e55141ff4123800602841bf8039024608040ba83a104b619444214123807201642c08123171a0e2c5d841238aaa130c2484039876200e45ea85b9233221b43ec910d17ed00e6245822f07621014a5d822f0baa0ec46018039024510162ea89af162908be02c83b116da000c20283bf0ac228542648981045d158600193c3080b016458983b1860210141d88bb4898b0efc2e694a72346441c066816b005a) (q (ReplayFast.packedGroup 6 0xf8c172801f075e03dc133851b00b217a42f9945d106a20fc34a87e3296648f40db826d187d043e59d910d107e1f8c91e88c5166903de02c83f315a22b542e984bd036e208ca2e40bb807a000c15280590232007c0aa85b9016e00e42f483af017603dc5818b8f08c6443428d8835107e2e443f18351247a2e24179858e81ef043c11540bb95322a14568815d221900f605b80bb003e02dc00188930ba224bc07b803d253a1ecc08483af28ba274c34a8303149252cc0da403d803e02dc01e80b7003e05542dc8003125e03dc18183af11261744a2e86950be620fc3f1801f029a0e4cab9936b149103de00f80b701ee224c2e882a5003e05542dc80b70796565c1818a0702ba24bc2f941558006007c0aa8cc302d2570408e4169803e00e40aa8059198649e426c80b70796216c6844155a22602ec05b41519556043c58a40bb860602ea0a6c2991126281c2dc954b106a1e2c88b95428177007c4de40b78006007c01c80b71716179c1fd801f007202dc5c580031496132462385d302a20c744198835179e46c43c5911f112602ec59b86350f5e44d434a80b50072007c62385d3149613242f383e30bd2311c3a188db0e7a452c351846b2b6a311205dc01f0072311c18e9113179d02de00f8039000617a42ea85b9016e01645668c47097a0c748868bcf106620d406d91190f16447cad18c3919862cdc4a98635226a4bfc8c08c490d2a1b4c0a9839306a251cc20b85090b1d02de00f80390b7217544be8a4b099205342f98bcf106620d4449911923621e2c88f8c47097e03bc0aa8383044e26ac393819703221a6434b9113166e1ebc97f80bb016e1d243a2877d02d21b5c30d8427096103de1818a18807b0c0c4f84003803e00f417c801f007a0bb401c800300b22e2c566857b0f4e311a001c01f007a0bb401c80031716061c5254003803e00f4176803900060bec50d4003800606542dd801f007a35a40ca85bb007203da001c01f0072224c0018acc832b007c01e82ed0072065440a8b06832b007c1769113057103de51e821714c5034e1ca924c80f70bfc515401f803e15ec9ef886d0fb217d436e837510d21d64360871e803f034c07b801f071601ec06d83b50b7200e42f486dd27be454c2b083730b1221a41e283890f8a0c8c12582c50e861a7c34e8017154a1db456f401f8072007a07bc05901a71b1c03dc0d30b7201ec07b84ad270903de0018039155e0c7457240d38b72000c01c85e907161b7409580d30b120bcc55682fd13e5034e9ef886d0fb2000c01c89f502a22b9203dc003007217a42dc80d315120e2c03d8a910dba0dcc6c686ff0c622a1a069c0030b7200e41da801f00061b749ef837326d221a443683890f8a443c3ec832301a60acc24c40f38b9223a200fcae5003e2b8a03dc23f151100e6079807b00b257049e18039077a036c14c82c70d2a03dc0ca85b903a207648c08b030ff22cd20ecc795106a44345c795a31879074654c8ad10baa2adcade4195832a00e4079807b01b60a641de82c70d2a4f0cae081d10b720ed439489350d91074601c80f300f6036c14c83bd058e1a542dd83b31a9250c20cac0f300f600e406d80f707460ef41ec8299074a0c1c160824b058e1a549e180590b7206545438369076a07420cac07b00b203cc01c95c101b60a641de82c70d2a03dc1d183d9074a0c1c160824b076606541b483b30b72074636e872a832b2b740ec8a9a81ef0f6410540f597ae0c7462c403980f6074407995c100b2136401c84631396092201cc07b00b203cc0e884d9278616e4ae081192ab620d488f9599162a00e428d83bb01e601ecae081190af6556c41a878b223e1ebc10891590e521c9c05a815312822db45ea8bd70d2a1b4ca39819515a60a8420b8bcd01060c442844039877617442b189e12af620cc41a803917a6250488c878b09e203dc66780f50f5d074603d80f32786570402c81d103b612f4a3c86c883b7130c25e8aea83a3139403d80f32b8207a203dc1db00f603cc0e883bd041202442f383d9253a4b6411d92f283a3074449781db00f604ac18685630bea20d441991190ba203cc8898402861b074449781db01e60a64186850d103e2a6456880ef100a26aa286c0f303a2076c497807b025617442dc85f3106620d488c8403877a46045818cef13ba2cd2186c07b02560ef450c89f10b2a4dbc5248835094e460442241db83b6000c0e880f30bd20c342cf87ad125e16e42db8b1517a6556c1dd851b0af6174c41a945d17aa555c3c586950da61ebc10882a1016a054ca39914b0832105c23884030a1916de18e8ce51675167e00184d995560c74568430d83a235f208ec11d16d9076e0e882b90b7203cc0ed84d916da15ecaac8bcd073e0c3226cc14d0239076e49781db14510ae60018aab13e2053454c423b91360d120e8c1d10c820ae20e8c6c705720744001838b025608ec2dc85ed000645cc36e886d1b0e1f6424cd10d15650ae60e882b9071604ac11d94792a9a139215cc6c70571082e658820a83a316fc0e8439f86f24f1c9db41d183a2444c15c84c903d307a42ea863883d316e40f442b9800627b418e89f883a31b1c0e882b914fe27ac6728a94857307442ea838b0256178c1c5812b0b7217a42f695c30be620d43c5948f293e229c15c80b5099a34b48fa84710b6e486488e8e5a8573) (ReplayFast.packedGroup 6 0xc04d8bd718c2177c0b88b9326a20be46064171800631841e581710fca31720b8d51505f20db46068bb71881026e001809b17b22d040b88219172905c60018bd915960be46218bb70471026e0ec81730996026a063c28b110605c204dc5e126e2006c447929d0f6606743b4809b018e2f546918bcc818f031c09f417389960ebc2ef888f0dce05cc5b68bd50796176456586db26be0be45e695151fc2218c5df8363030f446411741738bbe223c37385c104060ebc0f88b91030e13442ad935f10c621a440984e9081a2e3c53c846b02e507c656581f10db63ed436086b90d7e3f2c7ec8cfd1fa507c661f82f9176e302a0eccb150bbe07645819371166a348c3f28b3c83b30ebc3f28b3d0db616f49af800d10d211ac40984cb09a2156c274840d02e71714205411d879617041d69445046213b43ed40cd9866235c60b40af81424e7a046c00317b24dcc5ff407b81ee04aca9e80f70256217c07b812b023a160c2e3807b0bba182ca53808d11660334966827d013212a4069802d22ce11b408980af03ca0e444ae82e6819b1b9c421408da94e171c0f89167220e026406683930abd01ee07b812b02e6023403d81958606236a0c3c6dd132d01ee08e80f70256160c2ee807b02260f8c08a81730dce061c9608e6b24f624b20c3c0f70256160c11d408d81ee04ac08e858300f6177404281730dce444c91f81150422044c0a983e3011a4b04735927b030e06542b8855c832b393471c41879496061c1b48a56811b48fc37382170aba15c434390ea810b06b44c986ff121901ee07b812b023a160ca5381d901a606ac0ff83630bba05cc10881530b8e04549f19113011a068c13d808504561b9c2ee85c70c1648fc0c3873700f6184c0ca85711e9240dc19d90f0811b03dc095811d0b0617740b98115222608ac046419587c6171c103872d0a760bbc23b81948477376c7e584611f8108aeacd85710c261b9c46d897a811b1b9c91f808c844f160c0d1421794c2292c53286870ae21b7c875417382e61604108d4a703f61d5406688bc81a71734254802d01a6087a0f4c15103d1082e00186e719a507a60018a5506e629a20edc00319060dcc62a41018bc604020ecc16b034207ea0e8cfb5025a376a0aec00302ba29520dbcc27180e0ffc6094187949629941ff8a5682ab000c30840f782aa1a440c39113060603dc4de418781ee061c525419f8bc21dc20cac39508d9064607781d481ef03dc3488154829b0c241b493e1227503de0c881550bbe05342c291d101ee0654181819f05fe28520cfc3730bb206dc03d4195829a055407b85df032247442c2820f032a354c1808a1a832b17640cf819506d206de37a819919f2159408a419f94ae28b40db913a81ef21c407b414d82aa06440cf81d1029a0c0c07b8a21114a15720a6c5c701ee348c0a68153220e0f0417f887116dd07460e891130c2507461e583732a29067e0c880f7033e07444388ba683a30ed407b935f10d21d6447d8871172d067e0cf8c67222644ec5f481b78f361f2a0cfc34d14ae444c0cac30117b506460aa8191032a0dcc1be8614832b1b740aa819524de1614a4e419582aa064436e81550dce444c0ca869b0bbe03dc1ed93710b8e14541038ea904ce0df4a6584dd0b6a067c1c9839506b209bc3968e8c833f11b423e8fd2801b1764102800c832b171c5f4814d02a606548834197884243320c8c585033e06449fe419587260e542ef80f707b64dc42e38515040e3aa4133837d29960d6413784dd0e5a3a342da419186fa449c254415581ee4f6c08ec0f500061d0c30882ff222628da07ac74301e903de08e869101ee05546028a3922260bf45df4155823a1a440aa830302aa03dc0c3d1130e05055607b8a4b22260bc4514411d81ee08e408e87ad000604741f285e701ee078c621947b189a1bd4aaa824318bd047600180f7023a055465d8c5e82ab000c62680030606295208ec0f7023a000c1ef81550dc631320aac00305ee295208ec003188622c45ca40f78a2a03dc0aa811c82e31614287918b051505769b98a7a823b047407b815d02d31eb40a8415d80061eb45344155a53a06741f287b30b8e17841038d811a364ff405885b5279e18bc26e415180061e12087c565238d03de087830301ed043e07b810f23a20f9c39b410f81ee05442e386dd06e6043c53685650d0e1c7c3ac8a430fbe0c52087c3e7021d054607b811d80060f9c3a1861105f2291a076c00301de03b461840f781ee1a448898736821f05340a9910707821cda07bc003021e308c65d80f71869043e001810f0c221d0c65d811d01ee2eea0a6c4d10ab6244208ec0030c221d0c65d86e70dba03b40898ea0821f000c5348cbb14f603de268855b0aad03d6001861114d102ee0018c88816f1f743b540598b163bba01ec69b0ad500e68a48414803f1b4c3674003816e007c01c85b9007a016405d927909b2000c684910d063a20fc3b28bcc8007000c05b801f02aa16e401e80bb00b2136407b8107261202cc2509337035e06d407a841313c220d43c5911f13fa54ecacc86950da62c54124851b220a2f540a9817081ef047417f8150817700f4001801f02aa16e405b80bb020e0ebc07b810f029a12f42618c4e829b007c1f18107075e03dc14c82e504ce05342e885d3187a31641b581b704ae26c20a6c1070532)))) (q (q (ReplayFast.packedGroup 6 0x12e42109049214e39ac93d9133050241d48568f550dba0bfc12a442da6a22cb49a8947918110e1673585a10d110dae343857d0bc21ecc1f28605026624b44418fba869b165c10dc1b726a2178410483e5253a1f8461685c5099602bc2978539184e11bc68284b90d0e1ab47358fae836f006c0db84df070906de1a6801b26a250a40db8abd158215c41b687f30db61a1c9a141b7a8520d3494e818509be006c9a886e1036e2cac59385730d0e0daca3841b78bc24d441f294290f061ecc07f8247253a06c41d592d90b8e10b431983810436054c02a8047036e260c70046e1875a4c422cbc01b07090d361a684df003650a41c2c58d015d0d369a88c11180a006c9a888ab157d006e94e819d0f6603fc4f3801b0996104c09f43399b160e14428419786722c540cb8aff069a0dd41b48a8126e22c5a19ccb1b069a0ce4a0692090cf21d040cb8aff07ca165c5409371284232b458a8b1f0dc234d437386870d1243ea2cbcb1b067215f42cb87231405165e58d819715fe0d3419c8cbd01ce503437792090d461a1c263871d10a2214c8d8911f162a46648a18b1c86732c6419c819715fe0d3458c93511021065e1a681970b2e280c3a087028b2f2c6c0cb834d0e822c642ef859715021a1c393888f163e15c43f986db10d21d6438f837316291c9e265834c832f0d340cb86191405065e0cb870386062c620cbc59715020d3458e8b1b0b8a177ca06860b162a16142c18cc10dba1b9c0cb8b208b2f0d343818b1924121a8c58d86870afa1c8c50184c70e4e214442991b1223e2c7458a85db01de165c8cc4727869a503437787170dba2c52391c34d0e2b1d0430c4703a64a2c841a685df06ee0f2ca8a8409163e1f6c2bf91192b1e0d342658a031a162c720aec15d22b232ec18a46fba8f208e2371cd4b05e11b7e30e94528daf17142da46cf8d9e0bdc1df911307b6109c1da85b906121eb424c83cf040a18b443193d90fa20a542db46cf8b72109c1b387ad093206241da8309079e1b743678153064a4e6c98987c08d9f109c455925b0a35053636e8367076a0c24192814d0f8204ac3e485e327e60d82364d3430e451b1e2b188ab0471156e2ad85088d330adc25680f9047119fe2bd80f90b7d17b62f6847f06e610322f6c1c90bda0ddc3a19213098615a490981c91a25197e2ae93c504d9194e4b089630d721b0487a464181b6125c32e955e8c731a6c1a846358bb608a205dc2e7241e02ea318c6dd081918be7dd85191f45188e11c82e70af61fb42ca461b8dde5032245c4cb0915121e243807a8c33177c6d640038006357a30ac0032979184e00186228c23000c6a745f5800652fa2f9c00329bd17be001947a8bdb000c6b645e98006350a2eac0031a81174e0018c7a8ba3000c4d245bf80062a9a2ddc003157116e60018a5e8b6f000c523459f80062f2a2cac003170d15ee0018ac88adb000c4bb456b800629a22b1c003183115860018b4a8abf000c621455d800631ca2abc00318d514ee0018c968a37000c53d450d80062eea284c00315f513c60018c7889db000c64644e9800630d2272c003180113660018c988993000c5b444c38006323a25fc003176512f60018b108963000c5d044ad80062e52250c003175512660018a2488ff000c574446d8006320a231c00317b1109e0018a54881b000c56b440b8006317a202c00318c1100e0018c4c87ff000c57e43fb80062b821f9c00315250fae0018af087b7000c51b43b180062f8a1c5c00316f50e0e0018bfa86a3000c5f6434f80062ffa1a6c00316450cee0018b54863b000c5ae431780062d0218ac00314250c460018b62861b000c63b42fd800629da17bc00313fd0bc60018b3285df000c61b42ed800630c2173c00318450ae60018af6856f000c62d42718006324a137c00314e109b60018c5484a3000c615424980062fd2121c6e9226508fe0da91768477177c30782510c1908ae852838f1e7d086637d91f2842f0f8c99541f187d639520bbc3911d5d059646f82b5056e399a061c00301362d540b9800318462eac0018c8f189a322407c86a722e6218c8d884051905029e2e083af288a4cb44d6916f0fb61f7434b878b25fe059418b87d1014e030c3b782f90f69033666e8228818f19c423f40af8b8a186204dc2ff0135029603e930e8137000c04d8373014a02bc5b4917302e621bc5de87e3288902be04d80a5015e4d449b885e100360dcc36e817722e621a417c87c5019a305c1d888bb07ca09c4050824b02a6031a057c373015e45cc43787e3288a2de42ef81f10fca2ee20f8c37310de1f8ca228315170a21a43e28ae7176e2e7a057cb21099602ba0acd595069e0012052c09b014a05cc00186dd06e605648b9886910de1d643f1810f288a2eca0acc0031622000c5ae80030dba0dcc0ac810f169621743f1831502b62cca052c09b0dba0dcc052917310c621a443787c910261d643f18899062a043c0f8937126a24a740c28817182507c61b9917310de1f8ca2285df175e161408a40a58bbe026c05293710fca07c4108c4cb253a067400d87b30ada1da20f8cb1f1a462c5a052c7e9014a197c57f8b0d10de348c3f18b05062a2edc58040a586e60f2c0ec86dd06e6159434381590e3e214c42e911f0fc64dcc052831502b62cba0ecd51516b105ceae08b5282e34a7437a88268137) (q (ReplayFast.packedGroup 6 0x6e60b88499062a109c8b9874910c5057618a815d04060eec21386dd22e6218c434886d26a61f148878293052a4f143d783db049602d41de82c082bb0c540b8849902ba078418a415d877616dc1e7820302ba109c18483690dba45cc431886910da1f443e2910f06461ebc12580b5055a1e7c1ed415d877a0f6c213815d06120da436e886910de1f5c3e28cd882e306e40b881e9246d05c60dc83b3062a0e04a9e856b0b72109c1a487db0f9205c401443b3862a0df40f0c2f728f2109a0dcc3150ed20bdc21383b302be0dd42e091730dba21a49cd85470f8a1d6494e85b9065206140dc824b005215a438f81e10d0a021c1bc82908ed3179c89b85b9196a00a421386f506d21b749e6856504dd1d2688c87488cdf054c33742358b8e459c88392d100e208d23b2d20f06211d861d783b906a11d6e2ed82fc8eaf4a7403c87b28ea71d4c20183ad062d1d4e1d483b306751d462b1836904711d2690782fc843b467410e474587161eb40cb473d895a1eb418b47298392083c0af87b68e4f0f3c10287d1052652b2391c3e305d62122083c1070e4650a40f1812b073e0554950831505ee109c37783750ad220f2391c151020e50a40f1929d05ee04ac0f48d8d069615a42c78f7e80d31ae403447038e461ca4393873d1c311b960598cd1082634ec01646c785224b24143468fa3ba477a346c18b031a2e6a334c69b08c5174ea3c8b8c8a5305f437386151de913ee650858b1e9112cea3c85be86d70e041b542d98cd20b62216c2fb0606307a1c2d2d11dc90dae373817d012648fc7814355a07a41242208dfe84430f0411042478dba09b2087c57b0d8e13a2081c161081503fe201833b0aae046c27640f581ea006e00f95c105b6007c42085e707ca043c00f95c10f66040c07f801b08fe2754347868d2966100c016824722ca130c2e4836a821f043c88995c1036b0be4178410f8036444cae0810f036a12cc06d869502ee006c00f85e70e860e14909858f094a1af487641b5938e057c17c8238821f5704216801f8f5a0f5c10485e72b824a743a2801f0f060d54a1481e30a524edc1bc873f077a187c4af86e50d1e0bd40cb846309ca16ec36e8569080e0dd40af9063069e13ec781401f836a1ad438183d70e8a179c96c929d2b821eb410483bb0e920ef48de917d12ca0d141b18ccb074a0a4c087840d080a157c2b486f51b164f3400f840a821f0eec10191730dba218c43493530eb2174c08780ae8e930ec423191730dba21a43e2821d003616ea0dac7b301fe4a742f383d7036a0de404e898300651c0e3a287ad0e060bd40cb47038f5a0f5c18b8311253a0614ae083bd237a45f44b293b707e60d8c26485610bae15a438145ad8b5a365a3a2c7490d0a570411c87452852078c9db82ef0af60ef42b489130b3d1d26ae087ad05e21ecc07f929d0bce08e436e874503c614a40da83790af60274148815f06ea53e40298f028e8b570435a859f07ae0ef41f783630ac61eb417883091a2e057c8bd857a8d6b57043d682f505e2158c8ac86b510d21f1436e821d003615ea35dc6952abd1ad6ae082f504711ac693286b120da1aec83446b1a4ca1ac435a90668d631ac4932473d8e52111471947298e461c9c22d84431c351c9e22f845d146909de13b83588e47335ca9484610896429a2d4c5a30b511c0e37a8cf88a2f145c82946f187be299a370c4cb24d9124e1c891ae87331b84469839909251b8646986e108a610ec70d46e19c16111c83c463f969a31fc64082411889185e46c93e28c27134c2ee83e5104a45d496c8ce10221165e26984db02fd14be3a0921289670be42ea82f1265e08e2216c47f05f215ea16dc2db06a20be42cf436b880e13b21a0c2ed0b3e0bc425c869b0b5a456216dc2f505fe0b9a108d0c50d7a430200dc01b0bce0f94ae081e30f0605ce59f913d1309006e00d929d033a1ecc07f89e7096657040f1878302e60804029828682e70dfc0b940af85b602bc10882db069a0dac0db40af85b606dc1a6836b05b60d341a087b3085a31f464085d7099602bc57180ff253a036c2978d3b036914be6408555030a318c3a386f519f23112216c2db09961ecc07f85e107ca4b6494e81b1048e104c69d434185b60be40db42db85b6570412842db85b60d0417c846c85b70cac13686dd076a10b418e917310c621a43dd85470f8a1d64a14827109b21a9c2eb81e30f664a741f580e7030a0dd40af84a519f20ca40f08d170e3e1bc431f838d07120bd492982da885b09b436e942901a24f0c2c386e70c2627621a0d29d030a1eb418e83d70aba0f3417a8249077a0fbc1b1826d0b820c248cc8d17274a218c0af853b0f920fac06e83410dea13621b5c2f905ea2f921a6c7412b5506dead58741036d086e595938b178506de10d81b726a24a742bc842d069a307c60e8c2118361a1c25c84210bc24a743d983e50412132c1b5442d84364a742bc87b307ca06dc00d93510bc208245638ac51586132c5608687097210841b5d0a71cd649ec89986890c96125c4a6851329b50d369a8836b069a185c5959479180d0dae10d834d06ee17842e1929d0af21ecc1f2935104120dac39e92a11a0e183430592c30cf21c04a1b8133069613bc468436ba6a2086c1b5834d0c2e2cc4a3c8c0c86d7086c1a6868706ee178494e857907ca06dc1b58617085a) (ReplayFast.packedGroup 6 0x33488c87db115a2932066c5db0796033467b40cb818a4d441818a2f0196043c52680c522fe1f74388815726e251e44fb40d78d2a1abc49940c587ce0b3c17f824905de03141288bc501ae12fc08783cb26d209b2062c27107920f9c17783af04da076c9b495151ac2043c29d80c5097d0bbe1f583af015e12fc17782f72b22484a17bc3eb02ae0ebc05784bf1016176c13842ef9ace1362167c15104dd0766296858c8207040c1f9840d02ce1422081c61502060c5a087cb3903b22d3418e82cf161255c40c285e1021e2d6c3a0940d0dde0bbc545840716b2170c305855506ea2d5c2eb8cf885df07645a6831d0e820ed41678b09021e2d6c9b88cad02ae2d649af934911f50b3e0878b5b03b22d3418e8741281a1bbc59c86dd059e2a2ca4e82ed8e824d3a167c5d9031615a41ba8cf8821f07645a6831d021e14bc0ab410f863a043c2bf8b590b062a2c2aa82cf161207645a683cf0312186c1b786db06721c6a087c10f06390b3e18e85dd03b22d34ab8940d0a7204520ecd15703b20abc18e82cf02ae076403fc58300fd076618e82cf02ae177c545837705da1bfc4c9942916120f2c0ec857f10ea252c97342ed95162d6c99280af16110b3e0578b09063a132c16787db0fba446488f8cef16b62ce49b9928316b10b3e3888b3882df0bfc17c914716362f0c26593e70dca2f440b7937317e108be17c840905fe2f0c58d914706c6132c3bb93e70dca0e4c5e8814502d60d941b8897115b50816102914702320bfc4a883cb0fb61f7488c8bef0bb6337a102c2ff05f22f0c107840906c60b3c3ca836d02ae0814909822f0bb62fba167c2ff115a2f42102c205228e0abe1f3809a845308141f391130136055c102912904ce531c46286ab06fa532c48f841111aa026412c9255058908161028a9f04160c0c50e4225875e0dc43e98b09040e3ab41e080e302a60e9416083070641082e10585d31611082e9c582ff16e50816102820b044a0b3c3ed91192a462d6c9c582ff17e50896545938b05fe2ac2105c12b22ba1fb48af42058b8208148a98ace840b0f2c99783af03530ddc88d8c5282af08141058c63044a2e640d48adb02ae31c43f68c3a82af15742ee820b18c608141128b9903522b6c1e58747081254543ee8c6f000e15fc2658156844b02bc102420b8aba1c54102c20518c6157410586911689082e1028c6314b21574672936317b908161818a5883c315fc08a41a98aba0f2c26585df111e31bc9fa95148337083c2a092fe82af066c5a2410f8bc60452076c3e3277d03ae07480eb01da188c17782f3021d03b6076810f81d20b9c2ea856301d615eca3c82f106e61b741da923d0b121f742cc87c3055e22ec681859e81db50a407482e701d615eca3c82f10dba0bbc20384e9021e0344076410f8ac6175418489a90f9e1512075c0e905ce0dcc36e810f01d648c4434886f0eb21f8c0ab81a92a7a078c06282ef0ac623ec27441a9821e03a417383730dba03ac918886f0fc6055c43187c9014216540f082ef2276158c1be81a90e86082a0f0c0e905ce043c07580030b2a081436e923110d21f144318373076a07842cf8cd90fa20c1c18484e30ac5078608780e905ce0dcc36e80eb246221bc3f1911302af0b9c178809b288a54f42ca410f81d203b60a885b681d7170407582f081d303b42db80e90af64e04086c3010b3d03b6074857b2702167c07685630c5a1ad443182fd0b2a1f242f1913b05dd03a6074947927860bc2074c0ed0ac60f641f386dd021a1eb42ca939705de178c074410d85e2170410e40ed83c215ec6aa82f705f903ae2de886109d103a62db82390dba0ed437d82f1040e07242b68563021e0f3c0c493970b96043426985b508d603a48cc85930452060c17680ed0f321bbc260875d2b5e1cfa074c18906120f3c1ba886310d244643e487c5044a0d8419e94c9064a03ac07486f304c600fc0ab87b085fb0f649c0837f139e167c34d82fd0dc6053217ec37f07b2273c17893810b3e456443487c510c61f242e0801f0b2a08e436e82fd0ac61d4489d830927362fe4177815309d20c562c0852285fb0f6411c86dd06fe0fbc1c989cf19aa0bbc17893810b3e4564434875907b209442b286870e2e45a41a042f784720f642e785e30e5e0bb4177837903c215ec9c084a70b3e1a6c31686e310c616dc8d8881901423a9c1c9835b04a206142838565084212e409b852101ce12aa0f0c40128f20bc20c7c15503c2063c17b839f05e10bde0aa82f728f20e7c11c42f7873e15ea156c4ad096612f20c7d38103c6063a0f0c1e1222a065c14ac46328f216ea0f0c15502324e041bd819708c6167ca5d9173069e218c44691190256176411741b9832e118c1d894e10705063e1c58ce50979061e367814c82e30c5c2b093970979053618a817102ba061c0dc81e1093216e4213814d031e0bda0a6c15f07b205320c7c5b9084e046c28d84d30b020f642f1873b084e1b742e0811b0a360da49cd8153031d07860dc815d242506e62138029030e05740b88499062a4e5c2dc94791aaa0bda0c3c15d02e2126418a856b03d2061c01483ad1f16446c56582f706fa16e20c3c15d242616e418a856b075a05c424c83cb03d24da4a8a82fd0bb6202c08e415d8e8605c424c831502ba16e40dc85b7084e1d6c24c947922e60bdc431837b030d))) (q (ReplayFast.packedGroup 6 0x11447d18fbb06e23e4a228c451079210fc7c644519f420e647c8444f8b4623649a3863c889b3a6474a83711d25112e0e18e94889354545af4447888e1124844837121a911261d983652129111e85c907b063a42b216cc5dd0b5223c416c44458c5e3c82046d38108c645cc0468cbb032d110e831904506e24142042c4570109110622c8084887f1154042443d8976021221dc4b90109109e2b88084884b131c042442188a60212208c4510109103e22e80848817159c04243fd8aca02121f8c55901090fae226808487b7112c04243c9889202121e1c44701090f0622280848767110c04243a5888202121ccc43f01090dc621e808486cb10ec042436188c202121aac45f01090d3622d808480cb160403241dba3ba076a16cc5830c2d09de1ef827680cf019c16c43498232121a1a0c11900f50cf6327885486730d3400d41b7836e006a10cc5e304310c962e08a7486470ed43954321803a332218ec44f01090c6625685bf265e12f2183c4030aae13b446b833a81d703ac11c42fda51e134c4b6421d8ae602120efc15f079e06240ef85930ec5077e1ba821d03be1c14323406589a6252c94781a100c90bde0aa810e80f301e4a0042138b7e12f41c5915910d21f14436910f095a17041c583b90dba0dd40af821305660ca20acc1590e150bbe14c83bd07aa0e92167c65d05890226044808484e311dc8fa426f8bca21da136c53d0a8611e2128c09d012e00b2124d519045d091e4968084845f021434484310b4908a63438084843708a410d41d383a625d479c416f82de0212114c6c11319089635e86bf1f5d086e5298fae8417135c2884205821607f2101c085124a3e720f0c65510a9076e96e92d505c9070e2108084829f17d429440838106054417d8ffb0471020e0a88203077a076c1e281c90abe0f3c1e684ad047208242f3829901221a040a792c5081652148c685c90b6a2334238808329861b34331831907fa070a0edc1db03c212b41048151041e0b3410182a5077a0a640aa91810f96063c2f380910abe0c1c9628545081610142b791f48407339423141e1856e0544685879519ca118c1de918103b70bec11c41cd82be05845ea41a989a64e3a0cdc1cd0b221b9c0be85f502063c4a0c3c8b5005905be1aa94091bf6111c81d415d91da23ca0abc703010905361cc80848283169404241298a4e166c292410f821e444c0a64115816222a2087c3db021e0bfc2b5410f830e0de40a68e83030d032e8d0807a815f15f4042409b8b9217041dd878b223e29d41098d970b5e338a042c0af010a026c08780cb18fe52ec62240cb810a02bc23681150196320208ac085015e11b42ef8115010a02bc23681290a2a026c2c2863e825302140578ae3015e021404d810f28f23112062d24729b502f6277894c815f02bc0d481570136043c5268ce917a20ef405e83d726c20502057c09b021e055c97f8141017a0f5c062815f015e27dc6728ab101e70ef49b040bd82de055c04d810f0fa6050405e8715149902f60a087410136043c0ab8141018a066c07985550afe314c627816f02ba062c2ec809b021e055c3d780bd17a20ef40a080ef295e1e643cb875d0a8e50341ec92090dde1a8c3c3859d07e212bc1b1812881e7026c087815702324bfc0a980c5033605bc0ae8141189e03bca0681db09a603cc89041db98a6062c2b48ed913ca3d2a0b7c0c502820574567809b021e055c0d489f719d22ac41de874122e6218c88c94ab02dd06a638a814082bb031454f81570136043c3e98b8c82af05043a081db02ae05745c641578282177c0f085c30c1a1e44437809b021e44d410186d90daa365c0a0940d0dde48240f084df03521e2440c9119040a176c90881570df2082c30c82eb0256105c2b4818b295e206c2938897081e109434b89ba84171e2488c920f02ba301a102c15d189d080e0a0934b03c30574628809b2556043a0edc15d0f12050490486a3281a1bbc65e80e72ae206142f085c5022a1c5496585550a7212d409593bb189d06a60ae80c5159d05be0ab944f15d505763c8886f013645cc0874141818a0fac04d810f28f209b2062d34d018a1d0404d8141015e0c040ae40c5818a055c04d810f07761d0425f8141079e1a6c8ac8eb510c621a43e281570136043c101826d048e197c1848cfa82834e0412440c58e824e041248ffb05ea094204dc09b0d22026c9e1826f22260c04124409b810a026c2368c4527ce4e2c5f280d90996173410386dd0bbe045424a933f08de1a6c7da8fd311ba1b047e5409b810a2984180911317c9021617c809b015e02145c080c5021e25bc08c8c25019a23d460340cd85fe1f6c3ee911901990316062809b010a083c17c82ff0435032e2ef81e0813744a4042c2ff0606032c0628085013628749c58b72813702141079113018a08bc3ee911f02dd021608780cb02821f742e08085143a454c5264085821e0eb406280cb01362dcc04283c32916055c114820b111a2a7a04dc10f075a03140659443040a02168a080c507ce026c2c193f5010a23120a0c10f0196076c3c587af016a080c1f18271053208940a083cb059d050606583e30f161ebc05a911f1b2e1a541388299044a0eb406284cb0c82050400381a9159d0b3ea4880a6844b1f0c3c580c5171a132c1128141153d09c6062820516e5076e44b8a1d14d6) (q (ReplayFast.packedGroup 6 0x48549508679230a16d4365852d16ce4aa426e84ef1b02126a047c5c50bbe1834078848908ea1a7c34e85f10bbe023c10b86ab07460c6a078c5f10b8a177c3058217198203c43068fab1a7e05e409581c1038607fc793417985420f8c00b852d1a5211dc93a40f18bbe1714306860b2426163407884830746240a078c1c50df2177c015921325ee04ac0bc82eb100e03c4089844b045d05e60e286fd0bbe00ac90992f702560cac889863b0c3e0b349be88c504ce0964910822f296655ac0bc81c301ba44cc10d422f95ca0c0c4fc421b9dd637447d38f671ea60c7c12f420188e613da0ffcadd03322a820f9c391256d07c6212843b13f107a6a24872883cf29744fa8301155d026e04d8794837710fc6e741b99ba20dc46e7412da2563e1c3868fc081eb05449c0803301ea0bec18083d507160dfc4e7818f06fe273c9c081b88237003c09693810376160407a830107aa118c1a7837f139e065c08d83b103ce06b495a41bb801e0dfc0dd41db895a33bc2af41bb837604640078173025a4e0401981db1d4e0f4c1c9835903cf099c07a41db860206e41c541bb801e0fdc08c812d270206ec69a94590e5a463c35084cd0ca506ee0078ea7072a0e4c0dd826712e21fec0f6897e8377003c096938101e905ce07b812a825b1a0c00741259c260d94710410da11642bc1d28e2e81ff3ebc2208f8e81bb12ac0b940a59c3e0d94716404f825a2642007c11902a2160c09583410b0a03740198125001e029408680ff0232396c27c81bb009e202207fc1190c0a085c69a8cc103b6120c07f841c83b712ac6ef41bb8232396c27c950127ae1152086c0dd02a216141a081190b0604ac092800f021a05442c283410232160c09581250bbe0f8c735412586060492052c303023205442c1812b06821614052812585f610b46028241045d02960a885830b0a03740528cb1021b44cc3448d35032a085c30281d0814b05442c1858501ba0294a2f84670bbe32c49f58125042e043435485ff1a6a065418d84751fa50296212860509f2374c7d7821b07d602947cf419d8bea116a0b9cdcf1bae0e646e841258bbe1714306410d842e1b1404740ffa9d2368a06ec11901ba03fc0f4810c81ff16040f680ff0dfe0e1c0cf40ff86820c0c07f410d83ee07cc77381ed1e32050c06e8119039204ac086858709be0d7c7bd81c3024a3e0414186731e9e1e8c8998f86824b0e647bc928b1f0e1b7415b410d800a14747a6810c822b13441fc410d81ba04640fb81e91ef5037606e810d0c0a04642c1812b0b0a07dc0f68555006656147d58ea50606070c4918c85174a51ac26881bb07b9043606e85850dce0432072c29f05320392086c1951d4204947da40dd8b0a02640198119021a495406e410d806602642c2858322c604642ff86050bf20f8c99591a72336488443d40dd8dce06549158fb4806704349b885e1069200cc104811903b61cdc06e83e50f664a743c1819d2892360468d80b1024e04540f3818103ca170c14782010b6a39ac26a87010ef607c2093c3e50bc205ca08ac1190066076c39b810d07ca1ecc2f082091b02346c05882390b8616d426a811529d607fc14094f9040209240938e630e1e397a124d44b1bad08066ea81271cb9045601981db0232043439b823904121ecc2f083e51a3602c42e185b509aa36049b887830402045414194f9108508e6019810d0bc2076c08c873707ca36049b887830472092408ac1150511092601981db021a046439b834901ba08e4100929d0af20a0c32e845084731ecc2f083e50232346c058834901ba4a746c0819d041253ac0ff82590cba092436b41ff87ca1784a7593710f060a2c08ac81d058903762f082090b0650840d3942728922d9c1c8839b01ba04540c081fb0a3e490208ac5c309a64dec08a85b481bb509c0d385830bc2535c37581ff005a02c422780dd021508be17d8b2883b71a0c086c033021a4e040cfc30305f60b9a086c03301e903a6074823881eb0bec0864033844600cc180830301ea4e0465a87450932118c9ec839326d60ec437a86dd06d2055e1fe93cc80670f84a1080330532076c0cf8257013e17849b88cb105ba34d48c786c7051644f40ab822f090252ca16ec03307c2067c12b809f0bc256a49b88d0526660a2c40e94b280671a0c1a482dd27aa0f84a1084eb033e1784170803285bb0f84a1095a926e2082413582e305ba341438086cd19b500ce04f828b0066015c89e845085c30f842f08233284256a49b882091cd61a243108d351a0a0b8425344af8452070c7d144ab89563e4c1d28fa289570fac2208f8c894f2d1c66d4499823204aa09ccda10272043a24ac0ab24aa230c08844878bba47d223cc011083911be7a691cb027911b60a8810e85ab184c003819685a311b416a82d11e6111b674482d31d1511862a884612096147483244618a32145a22fc6ef04521c5a0abc27904f6055a049d23f01261b9c77a445d81061cf222dc6e71bb511568e0814c834711545d381a316ee4d8c28641a383460c04510445583460c0c51041a383462ddc28684550e820bfc5d344558c3214320d1c50d26c62e9c9c58b0d172245cca3c886f15461f8c05082af08aa068c3888b9c817702ec250445986a20ec4272838b0dee065a22bc4a507fa0ffa1dcc3bb0772065a22ac583055d114eac9896888a3) (ReplayFast.packedGroup 6 0x14cc4a684970b8a1de423585b30672298c1d7800d03e20ddc19d8a1f07964c94a8a812b0fd629ca19dc7570f660eac94e92d10a260294a6d86db14e500360878609111e4f8c9128a7302561b6c00680a5167e287a19cc425096a1dd4087431b8996259a18cc2390c0a11420c4cba9031231a218bc2f9036d0c461148fba85e3373c2088dd685d710847c942e7874a108485540a5814a42b471683a521110b8697b936d0e7d0b766ec8f95074a3e9216bc3a51f550af672290c9074a4272153c085074a42d214fc6430c924212137cf552a12010c70340a5814a41ec1e18e10814b1084052426784523f3a07fc0ff1ba507360e6819684bf434485491eb1e8109666ea83c91ba108f611e909721b2108471d423d847a42342078e14847b0c740428e308377375c0dd8dd4847308e411e8f9306ca3e8a11ec41107823e320adc3a51c05030e236815505e6056c061415582aa11b20dac22907fa1c720aac5ed02aa005c08c95c1055a1d0c06e82671eee08f40da847f28f2100a0dac0cd2889067e1c5932509c905560aa801b033e043a0b8c15f0105055600b82f302aa1284001831882ab17040aa82f901d5055623f82e7080620bc261401782aa096400b826f097a0c5c179825e802f05543a18155067606d40aa833b04b20ebc2b0831104de12f42ed880b07e605c40cb82af07c65394354829f29a2005a14fc25902e2036c0cb426f80360962094c1c3081604a212cc259021d097e0aa833b09920abc3f683f284b30554181833a82e3055417f833a82ab0c5c14f8561061205c4087825905e2570425e83d502aa0ee40cb836904be0fcc39388630c59097e14f856102e2043c0aa83b904b20bc4ae084bd06d20c241e785f3032e18b4431837f054e1f4212cc29f0ac20c5c1848155032e0f3412c85f3097a52543ca876484b305c4047415582e2043c00d829f0ac24e041f9836f077a05c408784bd07b205541788299062e0c2436e826f295a242a0aac29f27020fcc0aa84bd0ac20dbc0b8810f062e0c241da86dd05ae1f0443194c90e4a092c35d4171862e046412c825f057a4e041da829f0ac20c241f98367053212f41ea94ad10c61f041de83ef02e2466436e84c90b2653242f1896b030619f412586ef00f249543cf42bd841209641ea811904be0ef49c080910bce0fbc11992d9018a0d1214fc29f1ff60bc2150c47112cd0a7e1e9837905ea45f40cb426f8d2a036c163425f8602065a124c249003e043c1bc8259020e0b7a12cc2fb05e1092600f82f68483164c9c4423f86020e2a105c01b04160724156420b8312006c0aa94790abd05562b0818909790386041831681bb0ae41889479056d0316111846d021e54f40c8845d02aa179c1f292d90f66125402280e100a2360410c80ab02d208240a784d3018a0eac89980dc82ab54f40878169253a179c1f292d902aa08240cd85c923ea11c42f5940b099a396c95e8989236a266c15e8d04807709040c885c50bce0f9496c929d0f6600ec40e8e6b231624dc20b87eb006203c4105849728e6126c30292bf2b0e355c950826729c6247a105d29d0f6603c42f383e525b2171410485130156536c105802d017a12a40708605054503c64c785130a1d00ee0c885c50076179c304820901e211cc28188430bce06442e2803b0c1203c423983e50412121c2818637253a0d2c38440f18756114401dc1910f664a74120857f006200ec30292a1242a03c4a7182e31ac900ee0c8857f006209042f381f107561ecc94e85c5041200ec0a6841909de16d4238823f0c660e0411490568077179c0c885c50c1a15fc3d9929d07ca4b649689441257e358c01d8015083212448018ca5057a531a120c1910bce0f94265871510f24b64124824084af13bc246813e8493171440e8e6b231649ec2458145041509060db82f915ca10ec11742399f3e3e3c1cc8fae846f38c41d290b0845f08a47d741918bce082400d810f02a2055c3d683f3032247d4161847107f617ac206821b89a617242e086dd22e60da49cd886902a61d64285822919fd064600d810f02a21eb40ab942907f6142436d83f30b82103408193b4811f006c087403182ae00c4ab8819104362acc3a08715011d086e0ab81910d222a3438a86668323055c2e28191096a4b2a0c8c1910436055c34892090d460c044f4915910d6212c34d82290d85086e38a81568323055c38a815700621d040959571011e27b454a821b10e62aac0c88aac843727b417d8aa882af086c1fd81570b760ffc018869b253a16fc0e2810f27860fcc6cb88630f9244ec206421b82ae07fe2dd8ffb05ea15ea0c7c39f02a9055e15283ff0572175c018822f021e055c0ff85bf031e086a0ffc3d90f5a179c11b810703fd055e1fd86f5021e103436e8369032216fc3d6815707e508be1ff93c300360fcc2df911507f610348b9822b9b1244ea10dd11307e5063e107840d01e7086c0c7403181e60ffc01882b88437524c6cc40f381e61c5409540f380621c544fc8691151a086c11583d701e508ae018871513f21a445468741011e086e6728ab283ff043c17d857a838b0c042dd403187fa070c0c281c5006207fc3a0858e83ff0ce421d81fe806307140e1838f03823fec01887410cfe163c76241ff84561d0426641c583860e3c7d541798bca09bc55f40f18bbe171410483e52b56))))) (q (q (q (ReplayFast.packedGroup 6 0x3c960864f1d260184017827b0ca2193c3258f951ea23d9401a95810d661e747cb912d01831cb40608cc6811700d4a37958080c30a143278dce805f193c7ce400f805e193c0078f8c80830f34182402f8c96193c142800f005e38343268e1100c200943598e0f0e5a384c04587051c1100be017800f0c9e192c7ca402f87b60184326864b0c9e1944012800f005e01043028fef006a1accac081932125010635983db00c21934325864f0ca20094007802f06c601047f7808b1fe50106359864f0c9a1a1401a82b52b021e748968cc50fee0b3417d8041021e3a4c09885a108c61c841a04061801e0a143278e1520fe192c327800f00c242720c9c79d225a0f5a030c00f0ca2193c7fb864d0c96193c012800f005e00d4ac0879d225a331444382cd0c3e4282020c61f213d00be13d9019203a09ec80982851bde0f6c80b86b30116406a007c02504f6193c325864d005e0e94020800f20461acc812808b204d003e020802f074a00940308193001e181435990ca832700bc02083a5004a193c3268fab01171814399872d099a006c3a1837f06f24f0c4728591285a4a1c37681a880c300bc0308041006e0e94325808b001e432430f872d059a3f543a1866d06fe098c8a481428117192c0208025050a193c15e400f805e01840208037074a194432581cb0ece1eac44390c503261e943f7814303920dfc007808a839701040178037074a1944325864d235647c40c990c71ffa050c21581f51e19064e77486b31ffd010601783a5010a09ec14286510c960a9c8108ff91dd201843ce912d110e42dc85e861f0e5a0b34a5490ba805f0a14328864b0c9a18ec0178de31c3e38740218ee90f4a1fbc0208e1909c21052020c2850ca200bc6f1864b1c3a3ba43d287ef0086010401281f50286181471141438c76064a017c04104f60a14328864b0c760dc401781431be637846fa81f500863ba43d287ef03260a1413d80250c0a37e20c9c59109be1052017c7e70f3a010401282850ca2192c31d802f00863ba48c484151c6a36a426f81f50ffe05f486f804d08ee16342c885c7005a17e4484402f8fce0a146f38de503ea1acc6f48193099a16442c78ded09be13cc3a1841506264f0c01741938c0a37b20a1c651050a01bc1b88041225a331494982cd0c3e37a402fc043004a0a14325863b0c3e38dc72081f51dd21e943f7841509be16443028e48808309ec14286510c9619340a1804100be0ce470f8df71c865604924879d225a331494982cd0c3e391a0a1cdbf1b7a36ec6e1806f008656043ce912d198a4a4c166861f1b89017e02f84e7050a19443258de31c3a0c7c15a825480bf139c020827b050a194431d84150fce1fc489691e5085637840378cc525260b3430f8de8807301bc217402584f60a1400686510c9e192c7aa826f004a01d4ac0879d225a0f74327800d050a09ec3288f55032600e4012864d014a09bc32580752b021e74896805f0f4a1fbc1d286451e11017e703901520ea221c66283cd210d00960c980390ca200347aa827b050a193c325864d0c764acc01290851c0e40548448f051e720ad40a18665065e072c3d1908b0236137c29a858c804b064c20f80390aaa19440068f550c96193430e81d300be438c12f80251e1d017e006827b03264acc0e9805f00721944142864f04de3d54326863b2b020ad43d284370fde08f404581c9082a137c2c685350732139c1d143999dfe3b843328f1080bf018402f8f2e847b187431d8121082a4a1474284e7009d074e0c980390ca200341428f550c9619347148e2d1b820ad418f84e704a9064e328800d050a193c1378f5504f6192c326863b03260e640e98e291c4a0876ac084e1233d074e0c98349010a40a486895810f3a44b444390d326523b1c663866d21ae1cb411e4193869242048428e07202a560415a879d0f4a44b421b8887210e4ca47608cc7032619b410e908b0872074a1a4c3492102381c1ed907486930d2404283a521490d2670b83711c4901d61a49084807301d40fa8651001a0a14327826f1eaa09ec3258497009a00e4931840a807318ec26f803907fe10443d5888705ce187c1668cc5215241d4216d19f2b0110468d591f1082a560484240398c76381c01c83dc881709ec03a82850c96193c4a6853303ea1944006826f1eaa16342a9840b1c52243c1ee440b9f1e0d241d286b321561cb485843ffa02a0e9480f42e785ce421a1eece071c2e37c41c383d7998a0f36166861e80eb4acc328800d050a193c1378f5504f6192c30e84972a9e477c660807503ea187431d859109be0f341808a45021d0f3643287a50fde105470390151e7219948454075803a01340fa807502fd009627381cb00490ee6aa785310a5633041dc84cd07c61cec3a1837f27861644190938e877318146608216809307cc02443a383963d0a1ccce2d010a43521c3c3871c2e37c478b8e2a870f0e941738887203d0d2e30e8a44857b181415e4349a1520e9471443459ba60e947cf42a7854e38741b88e3486831b744e1433b8042085c30f4339a0020e946f541f19b9e0f0c7c6400d896a1944327864b001a125cab6955f016a07c400b8eb508761a6c1c141f18ca20034325864f2abe07c425a956d06721afc25a95a5092d0ce621d8b4f05fe065a0f8c715001b1094087843b096a193c325864d0c3a) (ReplayFast.packedGroup 6 0x126c23886050c9a263c01a85a10bfa016c13e800f1466018c03891a702220f84119888b08a5018e2d0864f021e1814326864b131e28cc213861d086a194431d86b30116018c7ab408b9d7a3b5476987070e5a3b5a031c2651cea39e4ac18e708083187401a843504fa003c327864b0c9a04cc09a80a100c6132c3a193c31d6e0102031c035014204cc02d861d086a09f400786510c9e0fdc26585ed00c3411c82a90111fd6121475f405b8c3a00d421a827d004a003c327864b0c9a018402d90c705620dc4877860521fd016e326864b0c9e003c012803504fa187421a806122e21934325864f001e009401a827d0c3a10d4030805b209e41041b890610c0a41ba02dc08b0c9a192c3278651001e009401a827d0c3a10d403080cf08ee018c02d9039059a0b4c30f90fc80c701142e28605005e039439b82a50e26018a072c3e305be0b940ae807b01c900be02280ab00e200ba067c64d0c96193c0078025006a09f430e843500c2022c2e2849b08e2049c0388111059a033c02dc64b0c9e194401a827d0c3a10d481c909d2192402c02d8cc4824f022c326864b0c9e19440078025006a09f430e843500c2033c81c900b1db655bc74040cf8c0a263c91f408b8c9a192c327800f004a00d413e861d086a132c0304063a122401485a8ed12b0640ca030c10f014201843a185ed20dd018609a8eb7014204cc9e183f70083066c4c7947307b2163c68083ef062607cc47e80e8806b193c325812723ae0b740128061021e192c328955f024e475c007864f0c9a033c01a812d214641ec7088ff50e86018c9e1808b002e075c6ca4035a08e37ec7f38743006a560435982b507ce1e8482187bd008104b634d86dd08c5033e328812723ae003c327864d0c7604b40a1805f030e033c6f241878db6064a0a1c63b0c9a193c328800f00c2049c8eb812d004a043c325955f0d0a050c3a193c307b2005c1f783930cd2061c0ca86dd0671065615a819309be0da42c3859119aa0ec20c3c5c106810186093864f00c21554302881b0287475c16b8dde80c3049c8eb8060824f003c30e891e80c3193c03040cf874a3fe2035c1271c95009632780250286061c08c84cd1eee475c03580ce830f050c012827d1eed050e0128119099a193c30e8605028609f421a8f6b1ece0dc47b241438c0a050c7b58dcb010a3d920a1c60523ae0182096c0850aaa017c1b884e11bc655746fe406180c2375440d83a51f4101860dc808507b63e3202fc06100bd02ae05880ab0935049e85183a52199016e02195b0806f13342e2958d0c1601c402d92bf024e00dca2040fb801e34d4015861f28d603c60f6862b2511033e6ef82d710350306021841480d701ac1ed808520fd01ae71183711c2901860308e1106e2387a030c3db010a41ea02fd09521720e9471c405d9ade35fc1b88d928067003c1fb402584ba003c012803307ee0464ac684cd0c9600cc0078651050e1714305811b1d4a01c4ab58a6f257e00de1c28235054500ce30e800f0ca20a1c21a8119099a193c302844d001e19441438119099a1714327864b00e2016c0198d630232003c328828700e2192c32784cd0b8a016c01992bd11421d542fe86050c9a00dc4ed83e30466079c07880af1cc206540e68f1280b749548d3849a806f13342e2864b0b4252cc0678477005f061c92a402584ba009418080e70c3a003c3288287086a193c325864d005e00dc30f804903e651f41818bcf0dba403c8519583219900de328864f0d66432c8508485201900be12e800f0ca20a1c08c84cd0c9a1814096800501ce046439887410f661cb4a3183031245009630e825d001e194414384350c9e192c1808f951f4a560c7ad400f801e192c012827b1edd003e326864b004a3f4c017863b0c9a192c3288285001e009497e827b00b6017402f803700c210543f3912d198e19b406040618c9a192c328828504f6003c017805b004a4bf430e91df00ba137c27380611e8a03ec7714061805e139c26f863b0c9a192c3288285001e009497e827b00b618748ef805d00be01ac03090051dfa03ee0fa87fe80d71e74896806b01833f546608fbc80c300dc31d88ae80bf379c6e38e431c6a010c6608fd500d61eac8d591f1115e105202ec63b010a379c6fa8dc71c86010c27084150fce44b4033806b1c823f543968e44804b016c017800f04f60a14328805f004a37246e58ee9225e0182012c05f00b6009400792c1050a1944090805d1ec23484302810f026e553c23b80fa80bb016c090805d005e00dc02f8ee901161e743d281c9225a1fbc02d802f001e009413d80611eee18140a140618c3a188466383570cda0cac8f3800480bf016c017827b0ca2017c03080851eae3dac774879d0d6644b40608fbe80c300bc14286510c9a18ec6e48dd500c2376a0c9c0430859017e02f802f050a1944326863b1bda392c71d80618086087202fc02f0ca20214803802f010a193487980370c763ba43d287ef28b5016e017800f2582016c0428e99001e0184960827b00be3a3a030d2c10c963a7202fc6b3001e4bf430e91df00b600bc01292c10ca2193c3268cc10772187c7598e8b1dba0ad4473405b805e009400792c104f60a14328864f0c96193430e863b1b6236bc6db8db900863ba43ce87a5225a1fbc8ef805b082a191494984e11b56017c1dc8db4805f)) (q (ReplayFast.packedGroup 6 0x1e603c811905ee0bec1cf80e880f3072400f811904460bdc026812b0316038401a80170382343c76f80751e320c0417d83ed009e03a40488299290a051a00fc04d08021eb40e4801e809b01e402681c9055a444c11f407982320312027c3b10b824ee2026c151009a0bec074404d831e04640e482230bc6013401a80e1029e037407784c1099a34b47768e9723ea0c848d3404d8b9a07240a883d9139e013c1df82070bc6087c883804d0b2e16d423e80790bea1b9c0ce8fd3050a1af47e5407982320bdc0e4822302a20efc1ec89cf220e087c02685970bc6081c2da80ad05f603a410c830124c20774134807d0e5a11dc03f8079037901f603a849d12021bbc03e83b080ff178c3968477062601e421a84f880fb118c1da830903061c9c120404f88021a443d6804f2226048408c812b0602118c1d881d5071501d61ba836f0abd013e03a807f0d2204643d6807d197602242df840d0dba133404485cb010e081c027813909fa038c06f85bb27fe0ae421e80ef1eaa3b0415a83a51d923b0c23e930c80fb01d434880870bea1b9c4bd40758d2203d41df88291c9e04643d68075244205fa03ace4f00fe1a44043811906a6140427f807d00ea13340524053850e0a3c02993ec80ff100426283bf1052393c8d186910f5a054c03f86d3011210342df83fb05720ed4091407f8b2e021c08c807512f648840bf95610906074203ac0890c61002e0059213020214143a1400ba426002c0d685dd0b06180c03f822706fa06cca26937b0c7a011c2d7810b0196120c228837d001a0392005d2130016160c08080f70142020c00585830b0201d42fa8fb482030dec3a140f78016160c3a1800b270203dc2c081ad02020a341ae80570a6a0532080d1d7029a03ee32e829081ef00cc4c940e5811615dc34440d1881e0ecc18e8e04816f109421d884e8017002c0d691d70dfe3242045c00d231d020e44686e680eb1094087406f80a204fa036c17b257d001e037807513da01ec0cb8007146652ec514400780de28b403a89ed00f60ebc0cb806d0052043c4468a2b000e20b203ac07500de28b4036802906ee020c269810f0afe0ebc0458a1508121f6c88c8a311ae6176c515823113260614080408b821e184c16182d5032e02dc515408394661984514407580da00a40878075269628ca03ac06f145a0ebc036802926be21bc3f1807513da01ec0cb921314560db4a22953d142901d61bb8d8b0dde043c909932b14560f143c0406f80da00a40378a33021e01d42978a2a80eb16f40878691032e12dc514406f821e01b43a7802880db01b4516806f145101c6006893680db28a41d4806f145a0dcc08786dd00da01ec2ef89ed0ad2446c2038a1514664a741f2818522464b640388a2b035e01d442e87e30ee6289c25481090e9901d6114871e80e30f1c37a89a90f9e4e72036c10f0bbe01bc516819700da45cc515886315961f2450a881707ca493a037c10f00de27b407b819722e621a4409889905da28ca037c3750ad21b740878691281a1d2c0cb406d832e01b4a3c89ec80db043c9b88a1507964da2035c3cf19e5019e393878880c7039c05a8da280c3176c08e405b85321b4417240598dce17d40354049a0aa056c823401f838218442c784a51e3d006e0248379003e016408787ad0492006c16181e30062020c2f39341253a0dd408781e90105016602487ad0bce041c9a040498036030c06880488037006c087816903c605f4081942900b6016202ec1c32165016e650855b0ff901562f49368809305a4087404388e6015427b9538806b05c400b40338ce200960068688801f3ac43a1400d801a0094327803323ae09f43258075006a003c086872d0d6600ba01bc3451f1d00be1738e2a801f0034012864d0c9e00cc8eb827d014a003c383802e806700d4328800d004a3d54007864f0c96193430e803320b24214871902d00864b8c3ce912d006e10d49428e291d924944024872d1fa900de007800d004a192c01990590c9a438c3288f550c9e421402192e30f3a44b481690a900de331494980368093019c715905b24a202148738cc121a5011680a908700ce3b02020c3ff1be100ce31d864d0c96193c006800f004a19447aa82b500661e74896861d050e10d401a8041136e1acc8558cc5205d010630f872d059a3da466290af20921c1c85640338066093c82e903c806b194400680251eaa003c327864b0c9a187401a8287086a43948469031216200cc3ce86b3225a0f5c8744037859a187c8704035801a0094327827d23ae08dc8464033808601b41f492e3056a438a017d03d20920e946ff4025804a00d413e8041021e00bc02d861d086a003c328864f0c96177c019833b008a00dc3d980fb0b06484c0ae8060808b00bc0128041021e177cab2402f804a010408785c50c3a00d421a827d001e193c325864d0c0a018c23b804500e2022c024802f0e6e039422186dd14510126326864b0c9e19440078025006a09f4020810f0c0a022c031804508ee17f42e2861d086a444c01780490c3e033c39f81110b4e558491f805c82231bbc0888ebb147a28e44678a048223043c21380af07fa04ac3f5853f040a27ea067c39126c9022e3a0810e80e31a6c02d4063804a0104087860500b6003c328864b0c9a018c0b283f50e2611a2031c041004a043c2e2864f0c96) (q (ReplayFast.packedGroup 6 0x157a02ac0310026072400f82ac80a7000c3a182668063006c08793c30036043c06c822900621d0c1a88003002607242f6800f009e43e48358e7f05664024139865700b1003e018801b021e003c9e18638801f1a6c009801f0716005c027803106a23fec1d883d5001e118a027c04f01d20b6a027c2f50b3e0e0c0188351003e0e2c00d8013021e483c3ca93c30f16005c3e9846280630f9c009801f05fe0e2c3b0803123b6013a018c2ff07ce004c0e482f300cd004e01880130036330c087401380a616ec00982ff08fd014e0188003003e006c0878861294e173406c911327ce05ac0298055026e0414675861f083a096c0558a7c80ab006c08793e702d6444c06c85cd13ce01540598ceb25c1014e018801b021e2184009805280ab4f9c0b594a7012a04cc069405380061d0c2fa86e721f61adc88040138036004c018c0550062014c206836306d24ecc0ff83fa80ab00c402981570bc60f6400b840d22e621a43ac86dd0b82066c269822906821c642aa86ef0a92515a029c01f006216fc00b800308fe17b43a183cb08ce45ba018c017003e00c400d810f2702014c7fd8055071617041d88463011a1b74184836910c64e6c9d287c902a60d3c89d831509c90156018805300aa006c0878ffb0abe007c256801722b2218c43587b910d21d6488c83cf270219a41db83d50be6000c050837f00d64f64134829104d60e541258057056e176c03087d10452000c00d810f0d1e10ec0a685ad05521a8c9f28da71cf60e9473b40618036043c05083cf00060e3415d80b515f2039c9428229028208b42aa832d066e1c7202ac017076e00c4029801b021e3fec00f93810006015425885d10b82456434d86dd10c621a443691190f8a443c050837f0522092c18685db00c208541948327016a02fc05c838906162be40738229045a06141a181f9074238f2030c01b021e000c1bf80a105221b749c0801f02a6059c29181f909e216040e3822927fe53c487b4055802e00c4001801b021e0c241b485c10d361b74191824b01420dfc14840538062006c087800301d2014c050837f0522092c1ec83ef074e0bd49c083b108c6023418486dd06d24f2a029c0311d4e0e4c1e9837b01d2007c9c082f50716118c04686dd10c621a488c875900a6061467a838280a7006c0878ca306b6155422f40318186015400d8017003e17cc16d85ef00a600c403085e905fe0e2c053846280c3005c2ab8403060e17042c084d30cde4ee2029c017003e006c08782af00a612842ab8403098608ac8ac4055818601bc00f85e9002e01549b482b680ab005c00f85e90bde0a9403080550959018600f85f3002e006c053951500c101be2f787530e86007c2f980170942155c201806f079e1b748b9830910c621a43e887c90f8a1d64149913b278a130c12585e305820e4439d86ef04521c6203cc0cd2ae501be00d80db021d01ae001801b021e02843454003800619dc01240318e8601fa001c00d0036043c00186890ce2189c04580a1050a00c400f807d0b1e115c03c806f00d609da03cc01f0c22070479a93b30bd900c6001801f00f200c400686890116189c33886df00fa18440e0858f08ae3d143598f4680fb128c33587428063000c018806f801a0a140724031800601e400f80310e860f7c0068285245a022c335806e806300c4001800d050a1a2404580c680f3006c050810e8063061416d801f1ff60f4c6aa91b701d6005c909821300620b2c1e882f5133e118a037c35900d70c3c0df40678b7601bc1a84053803e11641a8836d0761003e1dd83670612019c3e940038006003c024c01b00274f0c087400f8006003c024801327020de40cd8281002e007c02982ad1a4a51e43ca855f0d3201aa029d3810036043c0ab83fb081a557c9cf84810435004e00b80eb05ea0dfc14a400380920b6c007804906c6007c02986950026005c6cb8863223202ec00f800322dd004e32582810025014e00d810f0502557a024c00f0036043c024828100f20b14067829926460b941de813100a501e6007801b021e01e403e874306fe118c2dd94792786005a03ec01f071600341b1868500fa16ec1be83b108c61b7403f84e50dea44ec3e7871880ff0f8c19f407d803e0e2c03e89e31ff6005c23181df076101f61a8806f07c6178c038407980921a6c7eb869b001a003c024874306fe1a247fd801f15a6163c308845703823d12024c64b00b232c4344400f801e192c024807900b31b7c02c4079809232c448f405991461c8a024c0590036043c143800f0c9601e415f813f026e120496087430d12022c0248671240617ba03cc2db00b3003c9d986df123d004e00d810f14b60a74440400f850e006c08786510026036c0bb800f0d12022c3388738801f006c08780db001d014e3a18fd70d7e3ee2009c651003e006c087805704b6014c009801101aa04dc8f681170b5601e43a1918b28e6016203cc3d500e101be00f819e809f007c1c5880b07610136a9c8035813a01ba00fc08f0037006c07a81c501ea006c0a882b9006a16fc2ed801f054a01341fd911301e60fca026c03501ea006c00f86dd076a16fc15c944f02461e540a9911f1d5a45cc1f9403581ea006c0c8401f803603d4206401b82a2007c01a804d01c201e418082fb002e072415680e90412006c03a804f05de231c24f814b2539) (ReplayFast.packedGroup 6 0x1439686b101ae02dc7d9407f8a3a255a015c07f005603ac0728107012a02ac0b4885502ca34d20b4c0eb01163d3410141658c4a3aa49e7812281cb0394015c0a1005603ae048802d01d6107c4ca402b8056041e01881648057041c0958169004202540158d35030500ae03f80210156025401582030c3e21520c1c855040500860458033004101fe02b803100fd05fe01b812701fd04d609a817f00ea4d320bfc0570189014e7a6805282f3015c03c413580ae040a08cc091016a046420c813182620192070c13501c103d63468c74808f03d4023888b2ad64c22020c4db008104b6053812c82cb015c03e40a989a6048405441518b1a004a02ac593052d014e02a805302a1015602a8fa0828302d42a592eb0a9904e609c8084804f046400980271116050201bc165006d05a60bc800481ef03dc0b940ff81fe05a4178417b84fa29bc17441799a323c9a0bbcf1b1e420f0478e40a9814e0212028c0590eaa014423d841d197e1884054415782ae374a0b8c2291f5e3e8c1e18dd682d710cc0a6416981fe0d541754167814e11ba0b2c1f106ca10846e84083810e020a0adc087006a10720abceed03ae3df205ec0512a7202f424641558166095c0264125a3c2049421840cb8122025406591e1024b187423c40838166020a086c10d024a10841e1907c82a33eec1e08fac829f0eb4118413382660f248c9405ba3ae016a0a5cd31079234aa042c1bb010a11041b08f9081cf3f3c6ef84411f3903866eb8fbb07b63e8a041c083012a038407341479f8e3ec41e08fa482871afc79e83651e75010626b858c805f01040178387110e381a08fca17147a290c1e5811e827f18ac91c4085810a06ea09cc43508a102167dd80851f2504d612c836107d63e82096c0b5011e2622068c34901a20d240968e0906ca3862096c3490786108483b40e3805a107c0488057018e134c4c5802702620372063c12d011a024405080c704fa043c01280730342069c338809f01c6086408940c78122031c016841f08a1038e46582e90e6d031e016841f016a0244050804b2756015c063807d0906038c09a889d04f21cb416787312a7a04dea318736826b02440259131067a210a098c0b5117a14fc09140e380ae0244081402d816a024402b807d011a02d404880a12a7a027c04c8131049a030c19e93ab083a187421a8057018e120c2398909005a044c03e865d02661cb4171889d051100b601688cb066a1cda061c0b90186134c23980e28267084435b86b3217d04c60988133268e024409a84350dd21c2209ac091016a134c8e181e5111104ce098809108a104c6142800d01221a240458675026241f481d870d20ed04c600686890cea022c3388091021e079413e8285050604c4002870d1ef504c6810904b1ff23c2c85b90bb068e44bc130412d80ae03aa093c6750049048e02b820d0ebd048605a80250116255208ec3c70f01046626991c2822302d4a96410f804a022c4a1401980620b82001c0190005042e18d800282130c640014107ab0a000a082c4870005040e4ed800282030b6400140fda35a000a07bc245000503d611a800281e714bc00140eda4da000a075d379000503a607e800281cf08ec00140e5842e000a071c5a700050086010800281c3181c00140dfa81a000a06ec8750005034e3f58002819b4d8c00140cba44a000a063d3e300050316965800281874d2c00140bfa4d6000a05dd2f5000502e69418002816b177400140b38bf6000a055c5f90005029e2bf8002812b161400140918b06000a047c5c3000502363a08002810f132c00140838c1e000a03fc60d000501f6305800280f3182400140758c0a000a037c603000501ae300800280cf17fc00140618bfa000a02cc5c70005015e2e2800280ab3e7c1a68fa280a70ecc1e48fae802f000c0298715002e10ec57285c1062e2a848a98ad0802f08a4001801709963eba029c0030e2a014c21d8017099608ba029c003151a2b949c582ff156500c62ef8002803f03b400140178006005c370401b8006177c0294017800600cc00b801b0d721afc7e88fdd0c9617ec8c792068037000c019801709963ee42fd808b240d005e00180170ce2132c93d801e802f00c400181790d26005c2d0938b099604642ef86f1004a022c33b8d0500aa006c4db4055958622dc55f8a9715062af41d7807880a70f8c038404f96fa4eaa024c08b00663412018c7150005007e00185c50ce239a42fb86ac80370be421d8ae4802f036c0bc40138dc2000a007c6910007005c00981c90006055400783bd276e000a00bc0030802000c00981c90e860bcc00b86e70bea162c65090f2802f006c0879477001d000e00981c900ea000c1c092368007003c1ec917d00a6003c00981c90036043c02480170336082c00180310d2a036c00783bd003e006c087914d058e0b1414d8ccc8063004c0e4801f002e0ab46cb89c710c6057c88c855f2422176c06e40038062134c007801b021e497400186bd1d6a0c4c05a867b009e477a029c00f0026072400f801b021e18440e0805328ee1b9c2fa84fa80a7007c00981c90382184401880170d7a365c431886d2232443c009801f0fa6076c202404f80ee108a001c0031e421adc791403180063c82007c0310026072406e8053009e3fec0188017001e365c4319119002651e402a85db2422)))) (q (q (ReplayFast.packedGroup 6 0x102409587df014e1d64114923f0e3d00f6000800b00560f8c00689eb13f20f2c01e89fb009f029c0268028807b00040068a232a2900ae000800d00560be44f7402b80020f9c01593250256029c17c811e8057000417c8a1680170004015803d009e298c21d80310002002c4fa80af07be01c411492131f7601d47d7404f800200a4015803d009e0f7c5318053806208a403883fd05c20172027c001005200ac01e83df001a27d4531804d14ca101c525404d806208a403882e1038610ec0528d791206429a01ec03101be1bf4079808d07a6015c08180c5086201c4a5580a5072e019a015c02b006b0234028402b800200d40148a570dea00ac4fa836f031a298c0948821036900d6000802b13ea057401a8001015e08a40538a650db616f43d486c9007a282201ac031000200ac4fa80af0452057401a83e500e20e0482f4035806200044fa80af045200d41f180711f7500d6000822914c628f408980350d4e3b4c0198ece805700c4000802b14360f94a9e91230052472c03884af14c500ae0008a57079e013c531804d00f608a4504802b14ca1b6c213913510c621a488c8759066618d2015c0310452038c0068053021e00ac6998201010901360008a63005205cc0e18a0900aa0134532405587e20452026c00d079e06646768795009a133c1fe83f8809f000452b83cf001a03dc504804f005222c40cc8ced01362992027c00101ee02e448e4041825a02a2011c041004501360478324804f029c013402b805607ea022c05904410106000813500f500fe04780e8807300342c64035800200d450d403782fa024a01ac00101f21192017c001022500b62408972804707ec48281808043000426980a7039202240578229025a0484719401780aa053a009c9a10071000600b8051002601ac04b809d0002020c043846f148a14ac95785b500420944058804c8043021c0098017000211bc04b92e725ca008c01080db0a6e007c0854021810e00045228627004218743504021802e025c00092e7010e47b432940178042021c07f8001010e4b0409e4001809e00cc0458021010e000400d8d0501290006009804f0066015c0128021010600b404380c901aa05fc04b8251255e01042da847d000201a47d940018026013c01280d50042021c0bf8097255e020c02b802d0192094402085b508fa19dc097803311fa0a14000808b002e00bc0a28143036e10ec1ae855301e900be01783650d7e3c1a017c6bf1e19000600980d50192015c0278025006600b40418001005e025c12892af008216d423e86bf0d723f42017c021010e00da000c153009e00b400b808700020a0c14081568003013c0128677006600b400b8021010e3d5401f803502c2057c000829f04a61e743d2912d0fde00bc060812f0089000601080870d2a00047c74035810e3d5406d80d9009e00940108197056a000436f9084800300040438f55007e054c02780250cee00cc01080830c9200d406083310fce1fc489691e5005e094c14280971e02416405086e8806b00fc0278013004a19dc019802d002e008404384df02c61634129879d225a00bc0288097025e00d44d990a9198a40b2027c021010e08e2026c0ad027500d6009806b010611f415540218106004c0168087006a02ac01085b10082013c4dc80c904a1008604186a5009a008404380b28157021c026802102e1020e009802d016a020c0a8404d8026021c0b380870696056a010c087009a004c0418021073a01c2010c013010613bc09186a5010e02f401080130066022c04381550276025c682801b022d019e23980670156003448181d90b690146028868504cd01460108fce808f246c006804700ea029c05a800d07ca01c429b8757253a053402881b123f9012e025944081af003c009911300f6091c02380a5002600cc0bd87368197081c2418755040205b2004d21f0cb216d42818008816f032c05b83c907d632da065cd8f19720f6c6bc40b79aee0d8465940b3844a051a052c451047201d410140a1811e104c23e92b0813f510c1e58d70813300c4a934095854203f2048c275031101fe136838e80df07ac015406183ca00aa016c013001b003404a809100fe00b40378033011654e468281c6805b0034016807500c207bc04a80990116049c121810d02de1c1c0524099801a00b403a806102d501fe0168075016601841ef807101fe025400681ef005a02cc1ef807100c203ea016c07f00c20084016407f8866003603780250cee049c006808b0066018404a807f0042006c94e8075022602da03fc08702b605fa037c06100de01d403f80cb01cd01fe037807500c200b60168dde80df018404a809102e2049407f406183da01fa029c11902ea02d4098402d9f9e0fac7d5402b8056107c0168f4c805700ac03f80a1253a04d4029806100de038c095809f088a0564084872d0902120c0a5809903fa09fc13c82c50e6204da04fc0a101c604ac03f808b02b1026623985b504020522029c07f0202026404580528133028403f810102b204aa03fc0a1253a00ac048809500ea02cc0358f4d00fe08e4012809f013218a495780d7234e488494f40d7814202447a6802b00ea01fc11c827d011600cc05bc2e9012204ac59288fd023610ec520407f81223d34050802b00ea07dc04a833d251607840bb8f4d067a04d4095814700fe) (q (ReplayFast.packedGroup 5 0x6b400a83ad002e018c04f4013806a3e847b58223003e02640178e991d76013c60a8acb0025001e0108006806300c4065400980620022000c001009501ae00080f080d3000409f4067800201b2032c0010259018e031800680bf00c4038405d806209c202dc425000d0166044800680ab0004537404f80021192026c1cf000d011e0188908808b000409540439b46001a020cca7000d00fe0008428807b2a3c003403b81de001a01bc301000d00b6181800680530bec00340278062015c03c80e1010a14f4985401d80620f9400683ab00e20382008c01d048d002e0008040800f0004005803d0062001c0138029024e00b40088439071e020429e873f013234141c8839b073a0054042865d00fe0b2200ac001018e49da008c001005a00a4013800b07ce00544c9801100ee031c05192bd02ba01141b540118022001c014801d824e021200ac029024e013a008c029004e0494013802d000e00a4083812713260444a8e801d002a004420d8141008e013200ec029004e002c0038127005a4eac20e861d086a477c00e9297015e008c01d402d800e00a408380270e6a4b9c008802d083a016c30f402d805219ec0038127027100a60188001004e001c014807104860e441cd923f005a111c02f8283286a033a016c03100ae1974a9f8493090201e2014c0a5000e009c076865d0059009e0188007004e00dc17e954f00e20e441cd8029050a0a0416080cf0912123c0684029806200dc038839d07360e4401380331a0a0264012800705fa553c02b802900f2373401f804300c2091a01fc03100ae01e4287803f0f1d00a60008029000e002c1f3815d0382118201bc027006e0132027c0010052001c11483fd1f7501360038708806f00040038027006e00a4018803700ae01e40268f4d014a11cc281824d00e60562026c03100ae01e40278451016e0132027c03100ae01e41708085073a013627a930a806f00c400080dd00ca252c09692e701521cfc1ce80c2804f00c402680370116001c02b807d127a105c32d802723ae4d1c145404d8062022c003805726da01f40268078806f013c0458036809f4db40698051082e24f201bc031006e001c02b807d009b1cb400380a5090204cc94b403b800200ea023c93d279d00ee4fd811d13e500de018800702f100ae0008046800f00ac006803700760004015804f000e444c01b80a70052013402a8a0c809b00dca3c8001014e00a401583e5009a293a02ac3e5009900de000804f000e444c000800d006d013e17f800a807b0bfc003402b8002002c01583e3007a015450f804f0346198450c404f8002013a02ac03d001600041bb8555264a) (ReplayFast.packedGroup 4 0x2dfc034809105a10046024800e800b0144002843b0022072401d8223015e016400b801e802300b402880110452015c00680050876088c05f8023005e0f8c010805f01c6086494280e080470034002803b1d36007c673812707fa11342418043008a030c19e4011800a014401a803b044608a40088075004600bc55f8e9b0d4e00cc74f40238452088c002803b07c6008402f82191d364a1402a80e08023001421d82230022006c026402180a6011200cc05f0032029200fce9900ea3a5a00bc0550027374c03a8dd4801f08a47e782291f7601d400840058026001400a800f002600b401b8be6802b00dc0cb4013800a444c0098a8d026a00b45a74013800a444c0668b4f07960ddc9928449000e0112008c22900b63eba002c051006a083c002800d00ea004402280a7002601640168c8500b605846e980671dd9004e006802d15c90046028800500ea00d40168515001a088c572805b00b256fc0358dd2800b001400983108017015c05f805d020a030c23a81a500220184005401380ae02fc05783fd084e0114009801101c2120c2398015020a00fc0208ca8802b015c05f8013002211cc0238af3045234cc01380228027038c0328af2800b00d411180330116049c01280050cee004c05783fd084e1c3402280dd0a9e321457981850356))) (q (ReplayFast.packedGroup 3 0x109c005400f806a0014016802916fd002e00581a2800f03b40038555001d001e0018005001a022c019801b1a0a2a84017803d152d000e01a801107ca0724057805900be000c003822900b638cc71380751c7d001e1f2805f00023444052930f06be3412001c00700050046002802d00262c1c057822922262e2c4898b70800700b40028003034615d45c585bd06ea08a41a040038006072400880bb00620eac06b4011805600e2001c00300260052001c02d0026000c5a885750021004e0168005258a016c057800f0066022c00980071a0a068a009c005004a19dc045803300b202bc0e480510026006c6828099005e) (q (ReplayFast.packedGroup 1 0x3400e806f10850006001800707ca0eac028805f021201d400080e0800b0824001c035000600140168ba5001e0f8c54e800d0452017c0108fbb1a66) (ReplayFast.packedGroup 0 0x80050006001c1f2953d0032015c239800900be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36375 : (runProg 6 (evenMask 217) (s36375,get4 s36375 0) p36375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h80 h84 h90 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s36375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,Z7536,(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4751,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5494,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2473,Z6833,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z129 65),Z3990,Z7741,(R u65 Z129 65)⟩,⟨(R u84 Z1030 84),Z4906,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u102 Z1962 102),(R Z5711 u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2616 113),(R Z7030 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,(R Z4160 u103 103),(R Z7850 u64 64),Z329⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5059,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2178,(R (R Z6173 u16 16) u80 80),Z2178,Z2178⟩,⟨(R Z3049 u124 124),Z7240,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4427 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5225 u100 100),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2272,Z6594,Z2272,Z2272⟩,⟨Z3422,(R (R Z7438 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7598,(R u65 Z27 65)⟩,⟨Z722,Z4777,Z722,Z722⟩,⟨Z1770,Z5536,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6854,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4020 u103 103),(R Z7765 u64 64),(R u84 Z184 84)⟩,⟨(R u93 Z1083 93),(R Z4929 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1983,Z5954,Z1983,Z1983⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7079 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u24 Z359 24),Z4207,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1328,Z5096,Z1328,Z1328⟩,⟨Z2211,(R (R Z6294 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u62 Z3175 62),(R (R Z7301 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z542,Z4486,Z542,Z542⟩,⟨(R u93 Z1494 93),Z5253,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6713,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,(R (R Z7454 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,Z7692,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4818 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,(R Z5592 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6874,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4074,Z7783,(R Z269 u38 38)⟩,⟨(R Z1142 u88 88),(R Z4969 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2040 56),(R Z6026 u64 64),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7129,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z406,(R Z4317 u90 90),Z406,Z406⟩,⟨Z1383,(R Z5122 u90 90),Z1383,Z1383⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨(R u127 Z3300 127),Z7372,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z561,(R (R Z4557 u100 100) u103 103),Z561,Z561⟩,⟨(R u93 Z1534 93),Z5420,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6756,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3563,(R (R Z7471 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7713,(R u1 Z91 1)⟩,⟨(R Z958 u20 20),(R Z4849 u100 100),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1838,(R Z5638 u90 90),Z1838,Z1838⟩,⟨(R u49 Z2578 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4131,Z7808,(R u102 Z292 102)⟩,⟨Z1190,Z4997,Z1190,Z1190⟩,⟨Z2150,(R Z6098 u64 64),Z2150,Z2150⟩,⟨(R u62 Z2965 62),Z7180,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,Z4346,Z472,Z472⟩,⟨Z1412,(R Z5166 u103 103),Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z6502,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3339,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z589,Z4654,Z589,Z589⟩,⟨(R u93 Z1593 93),Z5448,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6793,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3618,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R Z7556 u64 64),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4757,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5513 u90 90) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2483 u80 80),Z6841,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z159,Z3995,Z7745,Z159⟩,⟨(R (R u84 Z1037 84) u88 88),Z4910,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u102 Z1966 102),(R Z5727 u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7055,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z340,Z4167,Z340,Z340⟩,⟨(R u29 Z1255 29),(R Z5063 u100 100),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,Z6202,Z2183,Z2183⟩,⟨(R u60 Z3060 60),Z7257,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z518,(R (R Z4438 u90 90) u103 103),Z518,Z518⟩,⟨(R u29 Z1473 29),(R Z5235 u90 90),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2290 u100 100),Z6614,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3451,(R (R Z7442 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7605,(R u65 Z31 65)⟩,⟨(R Z747 u16 16),(R Z4800 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1787,(R Z5545 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2512 113),Z6858,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z218,Z4031,Z7771,Z218⟩,⟨(R u24 Z1098 24),Z4952,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1998,(R (R Z5970 u16 16) u80 80),Z1998,Z1998⟩,⟨(R u127 Z2828 127),Z7084,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z366,(R Z4222 u103 103),Z366,Z366⟩,⟨Z1333,Z5104,Z1333,Z1333⟩,⟨Z2215,(R (R Z6310 u16 16) u80 80),Z2215,Z2215⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7314,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4495,Z546,Z546⟩,⟨(R u29 Z1501 29),Z5262,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6726,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3498,(R (R Z7459 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,Z7697,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4826 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,(R Z5601 u90 90),Z1826,Z1826⟩,⟨(R u49 Z2532 49),(R Z6880 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4083 u100 100),(R Z7790 u64 64),(R u102 Z277 102)⟩,⟨Z1146,Z4974,Z1146,Z1146⟩,⟨(R u56 Z2050 56),(R (R Z6042 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2928 113),Z7147,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4321,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5131,Z1395,Z1395⟩,⟨Z2236,Z6386,Z2236,Z2236⟩,⟨Z3319,Z7380,Z3319,Z3319⟩⟩,⟨⟨Z565,(R Z4563 u100 100),Z565,Z565⟩,⟨(R u29 Z1555 29),Z5425,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3572,(R (R Z7475 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,Z7719,(R u1 Z101 1)⟩,⟨(R u84 Z968 84),Z4854,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1844,Z5657,Z1844,Z1844⟩,⟨(R u49 Z2588 49),Z6950,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z302,Z4136,(R Z7814 u64 64),Z302⟩,⟨(R Z1197 u88 88),Z5007,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,Z6114,Z2157,Z2157⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7192 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z483,(R Z4370 u90 90),Z483,Z483⟩,⟨(R u60 Z1417 60),Z5178,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2252 60),Z6542,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3357,(R (R Z7415 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z595,Z4733,Z595,Z595⟩,⟨(R (R Z1629 u16 16) u64 64),Z5457,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z6802,Z2435,Z2435⟩,⟨Z3633,Z7517,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R Z7587 u64 64),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),Z4762,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1735 u38 38),Z5521,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2487 u80 80),Z6845,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z166 u20 20),Z4002,Z7749,(R Z166 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4915,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u102 Z1970 102),(R (R Z5762 u100 100) u103 103),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2720 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4172,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1293 93),Z5068,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z6242,Z2187,Z2187⟩,⟨(R u60 Z3067 60),Z7270,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z525,(R Z4446 u90 90),Z525,Z525⟩,⟨(R u93 Z1484 93),(R Z5240 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6638,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3458,(R (R Z7446 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7611 u64 64),(R u1 Z36 1)⟩,⟨(R Z772 u80 80),(R Z4805 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5561 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2516 113),(R Z6862 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4054,(R Z7775 u64 64),(R u65 Z233 65)⟩,⟨(R u24 Z1106 24),(R Z4956 u100 100),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2002,Z5990,Z2002,Z2002⟩,⟨(R u56 Z2843 56),Z7089,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z383,Z4227,Z383,Z383⟩,⟨Z1369,Z5109,Z1369,Z1369⟩,⟨Z2220,(R (R Z6322 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u127 Z3244 127),Z7328,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z551,(R Z4522 u103 103),Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z5271 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6735,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R (R Z7463 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7702,(R u65 Z68 65)⟩,⟨(R Z906 u20 20),(R Z4831 u90 90),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1830,(R (R Z5610 u90 90) u100 100),Z1830,Z1830⟩,⟨(R u113 Z2552 113),Z6893,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z4095,Z7798,Z284⟩,⟨(R u24 Z1154 24),(R (R Z4983 u90 90) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),Z6062,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),Z7153,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z455,(R Z4329 u100 100),Z455,Z455⟩,⟨Z1402,Z5141,Z1402,Z1402⟩,⟨Z2240,Z6414,Z2240,Z2240⟩,⟨Z3323,(R (R Z7401 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z573,(R Z4571 u100 100),Z573,Z573⟩,⟨(R u29 Z1567 29),(R (R Z5433 u90 90) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,(R (R Z7479 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7730,(R u65 Z115 65)⟩,⟨Z988,(R Z4863 u100 100),Z988,Z988⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5666 u100 100),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2602 113),Z6964,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,Z4144,Z7830,Z310⟩,⟨(R u24 Z1203 24),(R Z5016 u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2165,Z6134,Z2165,Z2165⟩,⟨(R u60 Z3007 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z496,(R Z4382 u100 100),Z496,Z496⟩,⟨Z1425,Z5211,Z1425,Z1425⟩,⟨(R u60 Z2256 60),Z6562,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3373,(R (R Z7419 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z605,(R Z4738 u90 90),Z605,Z605⟩,⟨(R Z1654 u88 88),(R Z5466 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6810,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3641,Z7525,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,Z7592,(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R Z4771 u90 90),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1756 102),Z5527,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2502 49),Z6849,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4010 u100 100),(R Z7758 u64 64),(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),(R Z4924 u90 90),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1974 102),(R Z5774 u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7075 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z353,Z4200,Z353,Z353⟩,⟨Z1321,Z5091,Z1321,Z1321⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7296 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z531,(R Z4452 u90 90),Z531,Z531⟩,⟨(R u93 Z1489 93),(R Z5248 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6666,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,(R (R Z7450 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7626 u64 64),(R u1 Z40 1)⟩,⟨Z830,(R Z4813 u90 90),Z830,Z830⟩,⟨(R Z1817 u103 103),(R Z5587 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6866,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z4066,Z7779,Z255⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨(R u56 Z2036 56),Z6006,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7099,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4235,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1377,(R (R Z5117 u90 90) u100 100),Z1377,Z1377⟩,⟨Z2225,(R (R Z6338 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7354,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z557,Z4527,Z557,Z557⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5292,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6745,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3531,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3862,Z7707,Z87⟩,⟨(R u84 Z922 84),(R Z4839 u100 100),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1834,(R (R Z5626 u90 90) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2556 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4122,(R Z7802 u64 64),(R u102 Z288 102)⟩,⟨Z1167,Z4991,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7157 u64 64),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z465,(R Z4338 u103 103),Z465,Z465⟩,⟨Z1408,(R Z5150 u100 100),Z1408,Z1408⟩,⟨Z2244,Z6438,Z2244,Z2244⟩,⟨Z3331,(R (R Z7405 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z580,(R Z4631 u103 103),Z580,Z580⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5438 u90 90),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3613,(R (R Z7483 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3978,Z7735,(R u65 Z125 65)⟩,⟨(R u84 Z1023 84),Z4883,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u102 Z1956 102),Z5688,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2612 113),Z7002,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,(R Z4151 u100 100),(R Z7836 u64 64),Z320⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5036,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2174,Z6154,Z2174,Z2174⟩,⟨(R u127 Z3038 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4402,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u84 Z1444 84),Z5216,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2260,Z6578,Z2260,Z2260⟩,⟨Z3384,(R (R Z7434 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z612 u80 80),(R Z4743 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5482 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2466,(R Z6817 u64 64),Z2466,Z2466⟩,⟨Z3649,Z7532,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3656,Z7546,(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4753,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5509 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,(R Z6838 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z130 65),Z3991,Z7742,(R u65 Z130 65)⟩,⟨(R u84 Z1031 84),Z4907,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u102 Z1963 102),(R Z5712 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2617 113),Z7039,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4162,Z331,Z331⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5060 u90 90),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2179,Z6182,Z2179,Z2179⟩,⟨(R u60 Z3054 60),Z7245,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z4430 u90 90) u100 100),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u29 Z1468 29),Z5228,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2275,(R Z6598 u64 64),Z2275,Z2275⟩,⟨Z3427,(R (R Z7439 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,Z7600,(R u65 Z28 65)⟩,⟨Z724,Z4778,Z724,Z724⟩,⟨Z1771,Z5537,Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z6855 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4023,(R Z7767 u64 64),(R Z189 u100 100)⟩,⟨Z1091,Z4930,Z1091,Z1091⟩,⟨Z1984,Z5958,Z1984,Z1984⟩,⟨Z2787,(R (R Z7080 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z360,Z4211,Z360,Z360⟩,⟨Z1329,Z5097,Z1329,Z1329⟩,⟨Z2212,(R (R Z6298 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7303 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,Z4487,Z543,Z543⟩,⟨(R u93 Z1496 93),(R Z5258 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3493,(R (R Z7455 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,Z7693,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4819,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,(R Z5593 u90 90),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6875,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4075,(R Z7786 u64 64),(R Z270 u38 38)⟩,⟨(R Z1143 u88 88),(R Z4971 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2047 56),Z6030,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7137,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4318 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,Z5127,Z1388,Z1388⟩,⟨Z2233,Z6362,Z2233,Z2233⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7374,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z562,(R (R Z4558 u100 100) u103 103),Z562,Z562⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5421 u100 100),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u109 Z2356 109),Z6759,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3564,(R (R Z7472 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,Z7715,(R u1 Z92 1)⟩,⟨(R Z959 u20 20),(R Z4851 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1839,(R Z5653 u100 100),Z1839,Z1839⟩,⟨(R u49 Z2579 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4132,Z7809,(R u102 Z293 102)⟩,⟨Z1193,(R Z5002 u100 100),Z1193,Z1193⟩,⟨Z2151,Z6102,Z2151,Z2151⟩,⟨(R (R Z2993 u124 124) u126 126),Z7183,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z475,Z4351,Z475,Z475⟩,⟨Z1413,(R Z5167 u103 103),Z1413,Z1413⟩,⟨Z2249,Z6522,Z2249,Z2249⟩,⟨Z3341,(R (R Z7412 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z590 u16 16),Z4655,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5449,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6797,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3619,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3683,(R Z7560 u64 64),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4758 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2484 u80 80),Z6842,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z162 u20 20),Z3996,Z7746,(R Z162 u20 20)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4911 u100 100),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u102 Z1967 102),Z5732,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2681,Z7064,Z2681,Z2681⟩⟩,⟨⟨Z343,Z4168,Z343,Z343⟩,⟨(R u29 Z1260 29),(R Z5065 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2184,Z6210,Z2184,Z2184⟩,⟨(R u60 Z3061 60),Z7258,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z519,(R (R Z4439 u90 90) u103 103),Z519,Z519⟩,⟨(R u29 Z1475 29),(R Z5236 u90 90),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2291 u124 124),Z6622,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3452,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7606,(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4801,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1788,(R Z5546 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2513 113),Z6859,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4050,Z7772,(R u65 Z221 65)⟩,⟨(R u24 Z1099 24),(R Z4953 u90 90),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1999,Z5974,Z1999,Z1999⟩,⟨(R u127 Z2831 127),Z7085,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4223 u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1360,(R Z5105 u100 100),Z1360,Z1360⟩,⟨Z2217,(R (R Z6314 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7318,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z547,(R Z4514 u100 100),Z547,Z547⟩,⟨(R u29 Z1502 29),Z5263,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6731,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3500,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,Z7698,(R u65 Z65 65)⟩,⟨Z883,(R Z4827 u90 90),Z883,Z883⟩,⟨Z1827,(R Z5602 u90 90),Z1827,Z1827⟩,⟨(R u113 Z2549 113),(R Z6882 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,(R Z4084 u100 100),(R Z7793 u64 64),Z281⟩,⟨(R Z1147 u88 88),(R Z4979 u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z2071 102),Z6046,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2933 113),Z7148,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z5133,Z1396,Z1396⟩,⟨Z2237,Z6390,Z2237,Z2237⟩,⟨Z3320,(R Z7382 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z567,(R Z4564 u100 100),Z567,Z567⟩,⟨(R u29 Z1556 29),Z5426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3574,(R (R Z7476 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R Z7722 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z969 84),(R (R Z4860 u100 100) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z6951,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z305,(R Z4138 u90 90),Z7820,Z305⟩,⟨(R Z1198 u88 88),(R (R Z5013 u100 100) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,Z6118,Z2158,Z2158⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7193 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z486,Z4374,Z486,Z486⟩,⟨Z1419,Z5208,Z1419,Z1419⟩,⟨Z2253,Z6546,Z2253,Z2253⟩,⟨Z3359,(R (R Z7416 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z599,Z4734,Z599,Z599⟩,⟨Z1639,Z5458,Z1639,Z1639⟩,⟨Z2446,Z6803,Z2446,Z2446⟩,⟨Z3635,(R Z7521 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7588,(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z4763,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1736,(R Z5522 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2490 49),Z6846,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4006,Z7750,(R Z167 u20 20)⟩,⟨Z1042,Z4916,Z1042,Z1042⟩,⟨(R u102 Z1971 102),(R (R Z5763 u100 100) u103 103),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2731 u125 125),(R (R Z7072 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z350 u103 103),Z4194,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1299 93),Z5088,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,Z6254,Z2188,Z2188⟩,⟨(R u60 Z3068 60),Z7275,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z528,(R Z4447 u90 90),Z528,Z528⟩,⟨(R u93 Z1485 93),(R Z5241 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6642,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3460,(R (R Z7447 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7613,(R u1 Z37 1)⟩,⟨(R Z773 u80 80),Z4806,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5566,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2517 113),Z6863,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z4055,Z7776,Z244⟩,⟨(R u24 Z1107 24),(R Z4958 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2003,Z5994,Z2003,Z2003⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7091,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z386,Z4228,Z386,Z386⟩,⟨Z1370,Z5110,Z1370,Z1370⟩,⟨Z2222,(R (R Z6326 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u127 Z3245 127),Z7344,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z554,(R Z4523 u103 103),Z554,Z554⟩,⟨(R u29 Z1506 29),(R Z5272 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6740,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,(R (R Z7464 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7703,(R u65 Z69 65)⟩,⟨(R Z907 u20 20),(R Z4832 u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1831,(R (R Z5611 u90 90) u100 100),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z4099,Z7799,Z285⟩,⟨(R u24 Z1155 24),(R Z4984 u90 90),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2110 109),Z6066,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z7154,Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4330 u100 100),Z459,Z459⟩,⟨Z1404,Z5142,Z1404,Z1404⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨Z3325,(R (R Z7402 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z574,(R Z4572 u100 100),Z574,Z574⟩,⟨(R u93 Z1580 93),(R (R Z5435 u90 90) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3591,(R (R Z7480 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3923 u90 90),(R Z7731 u64 64),(R u65 Z116 65)⟩,⟨(R u84 Z1017 84),(R Z4876 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1951 102),(R Z5667 u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2603 113),Z6987,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z4146,(R Z7831 u64 64),Z314⟩,⟨(R u24 Z1204 24),(R Z5029 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2166,Z6138,Z2166,Z2166⟩,⟨(R u60 Z3008 60),(R (R Z7197 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z498,(R Z4383 u100 100),Z498,Z498⟩,⟨(R u60 Z1426 60),(R Z5212 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2257,(R Z6566 u64 64),Z2257,Z2257⟩,⟨Z3375,(R (R Z7420 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z606,Z4739,Z606,Z606⟩,⟨(R Z1655 u80 80),(R Z5467 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6811,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3642,Z7527,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,Z7593,(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4773,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1757 102),(R Z5532 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,(R Z4011 u100 100),Z7760,Z178⟩,⟨(R u93 Z1076 93),Z4925,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1975 102),(R Z5817 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7076 u16 16) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z354,(R Z4202 u90 90),Z354,Z354⟩,⟨Z1322,(R Z5092 u100 100),Z1322,Z1322⟩,⟨Z2199,Z6270,Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z536,Z4470,Z536,Z536⟩,⟨(R u93 Z1490 93),(R Z5250 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R Z6670 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3467,(R (R Z7451 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7688,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4814,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,(R (R Z5588 u90 90) u100 100),Z1819,Z1819⟩,⟨Z2522,(R Z6868 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z258,(R Z4070 u90 90),Z7780,Z258⟩,⟨Z1120,(R Z4966 u90 90),Z1120,Z1120⟩,⟨Z2037,Z6014,Z2037,Z2037⟩,⟨(R u56 Z2852 56),Z7100,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4313,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1380,(R (R Z5119 u90 90) u103 103),Z1380,Z1380⟩,⟨Z2229,(R (R Z6341 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7357,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z558,Z4531,Z558,Z558⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5293,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2333 45),Z6750,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3536,(R (R Z7468 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z7708,Z88⟩,⟨(R Z934 u90 90),(R Z4841 u103 103),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1835,(R (R Z5627 u90 90) u103 103),Z1835,Z1835⟩,⟨(R u113 Z2557 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4123,Z7803,(R u102 Z289 102)⟩,⟨Z1174,(R Z4992 u100 100),Z1174,Z1174⟩,⟨(R u109 Z2122 109),Z6086,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7166 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z466,(R Z4340 u103 103),Z466,Z466⟩,⟨Z1409,(R Z5151 u100 100),Z1409,Z1409⟩,⟨(R u60 Z2245 60),Z6442,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3333,(R (R Z7406 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z581,(R Z4632 u103 103),Z581,Z581⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3614,(R (R Z7484 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,Z7738,(R u65 Z126 65)⟩,⟨(R u84 Z1024 84),Z4884,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u102 Z1957 102),Z5693,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2613 113),Z7003,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,(R Z4152 u100 100),(R Z7841 u64 64),Z321⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5037,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2175,Z6158,Z2175,Z2175⟩,⟨(R u127 Z3042 127),Z7206,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z507,(R Z4422 u90 90),Z507,Z507⟩,⟨Z1445,Z5217,Z1445,Z1445⟩,⟨(R u60 Z2261 60),Z6586,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3385,(R (R Z7435 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z613 u80 80),Z4744,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1659,(R Z5483 u103 103),Z1659,Z1659⟩,⟨Z2467,Z6829,Z2467,Z2467⟩,⟨Z3651,Z7533,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3660,Z7547,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4754,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5510 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2478,Z6839,Z2478,Z2478⟩⟩,⟨⟨Z139,Z3992,Z7743,Z139⟩,⟨(R u84 Z1035 84),(R Z4908 u90 90),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u102 Z1964 102),(R Z5725 u103 103),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2628,Z7045,Z2628,Z2628⟩⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5061,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨(R u60 Z3055 60),Z7249,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z512,(R (R Z4432 u90 90) u100 100),Z512,Z512⟩,⟨(R u29 Z1469 29),Z5229,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2281,Z6602,Z2281,Z2281⟩,⟨Z3433,(R (R Z7440 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7601,(R u65 Z29 65)⟩,⟨(R Z745 u16 16),Z4779,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1782,(R (R Z5543 u100 100) u103 103),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6856,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4025,Z7769,(R u1 Z195 1)⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z1987,Z5962,Z1987,Z1987⟩,⟨(R u56 Z2793 56),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4215 u100 100),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1330,(R Z5102 u90 90),Z1330,Z1330⟩,⟨Z2213,(R (R Z6306 u16 16) u80 80),Z2213,Z2213⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7305 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z544,Z4493,Z544,Z544⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5260 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2315 109),Z6723,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3495,(R (R Z7456 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,Z7694,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4820,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,(R (R Z5598 u90 90) u100 100),Z1824,Z1824⟩,⟨(R u49 Z2530 49),(R Z6877 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z4078,Z7787,Z275⟩,⟨(R Z1144 u88 88),Z4972,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,Z6034,Z2048,Z2048⟩,⟨(R u113 Z2921 113),Z7138,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4319 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5128 u100 100),Z1389,Z1389⟩,⟨Z2234,Z6366,Z2234,Z2234⟩,⟨Z3317,Z7378,Z3317,Z3317⟩⟩,⟨⟨Z563,(R (R Z4559 u100 100) u103 103),Z563,Z563⟩,⟨Z1553,(R Z5423 u103 103),Z1553,Z1553⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6760,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3566,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,Z7716,(R u1 Z99 1)⟩,⟨(R Z960 u20 20),Z4852,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1840,(R Z5655 u103 103),Z1840,Z1840⟩,⟨(R u49 Z2586 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z294,Z4134,(R Z7811 u64 64),Z294⟩,⟨(R Z1195 u88 88),(R Z5004 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2152,Z6106,Z2152,Z2152⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7188 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z476,Z4352,Z476,Z476⟩,⟨Z1414,Z5172,Z1414,Z1414⟩,⟨(R u60 Z2250 60),Z6534,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3351,(R (R Z7413 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z593,Z4656,Z593,Z593⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5454 u100 100),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2421 109),Z6799,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3620,Z7492,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R Z7563 u64 64),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4760 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R Z5515 u90 90),Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6843,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z164 u20 20),(R Z3998 u90 90),(R Z7747 u64 64),(R Z164 u20 20)⟩,⟨(R u84 Z1039 84),(R Z4913 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u102 Z1968 102),Z5733,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2708 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4170,Z347,Z347⟩,⟨Z1278,Z5066,Z1278,Z1278⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨(R u60 Z3062 60),Z7260,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z522,(R Z4442 u90 90),Z522,Z522⟩,⟨(R u29 Z1477 29),(R (R Z5237 u90 90) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6626 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3454,(R (R Z7444 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7607,(R u65 Z34 65)⟩,⟨Z750,Z4802,Z750,Z750⟩,⟨Z1789,(R Z5559 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6860,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4051,Z7773,(R u65 Z227 65)⟩,⟨Z1101,Z4954,Z1101,Z1101⟩,⟨Z2000,Z5978,Z2000,Z2000⟩,⟨(R (R Z2836 u103 103) u120 120),Z7086,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4224 u103 103),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1363,(R Z5107 u103 103),Z1363,Z1363⟩,⟨Z2218,(R (R Z6318 u16 16) u80 80),Z2218,Z2218⟩,⟨(R u127 Z3242 127),Z7321,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z548,(R Z4515 u100 100),Z548,Z548⟩,⟨(R u29 Z1503 29),(R (R Z5269 u100 100) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,(R (R Z7461 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7699,(R u65 Z66 65)⟩,⟨(R Z904 u20 20),(R (R Z4828 u90 90) u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1828,(R Z5603 u90 90),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4091 u103 103),(R Z7795 u64 64),(R u102 Z282 102)⟩,⟨Z1148,(R Z4980 u90 90),Z1148,Z1148⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6050,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z7149,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z5138 u100 100),Z1400,Z1400⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨Z3321,(R (R Z7398 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z568,(R Z4567 u100 100),Z568,Z568⟩,⟨(R u29 Z1564 29),(R Z5431 u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3575,(R (R Z7477 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,Z7723,(R u1 Z103 1)⟩,⟨(R u84 Z970 84),(R Z4861 u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 Z1886 45),(R (R Z5664 u100 100) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2590 49),Z6952,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,(R Z4139 u90 90),(R Z7822 u64 64),Z308⟩,⟨(R Z1199 u88 88),(R Z5014 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7194 u16 16) u80 80),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z489,Z4378,Z489,Z489⟩,⟨(R u60 Z1420 60),(R Z5209 u90 90),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2254 60),Z6554,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3366,(R (R Z7417 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z600,Z4736,Z600,Z600⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨(R Z2456 u64 64),(R Z6805 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3637,Z7522,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7589,(R u65 Z21 65)⟩,⟨Z696,Z4769,Z696,Z696⟩,⟨(R Z1737 u38 38),(R Z5524 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2497 49),(R Z6847 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z172,Z4007,Z7751,Z172⟩,⟨(R u29 Z1044 29),Z4922,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1972 102),(R Z5768 u100 100),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2734,(R (R Z7073 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z351 u103 103),Z4195,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1304 u90 90),(R Z5089 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R Z7291 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z529,(R Z4450 u90 90),Z529,Z529⟩,⟨(R u93 Z1486 93),(R Z5242 u90 90),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3462,(R (R Z7448 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,Z7614,(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z4807,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5567,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2518 113),Z6864,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z4062,Z7777,Z247⟩,⟨(R u24 Z1108 24),Z4959,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u56 Z2846 56),Z7092,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z392,Z4231,Z392,Z392⟩,⟨Z1374,(R Z5115 u90 90),Z1374,Z1374⟩,⟨Z2223,(R (R Z6330 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u127 Z3246 127),Z7346,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z555,Z4525,Z555,Z555⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5285 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6741,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3517,(R (R Z7465 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7704 u64 64),(R u65 Z70 65)⟩,⟨Z908,(R Z4833 u90 90),Z908,Z908⟩,⟨Z1832,(R (R Z5612 u90 90) u100 100),Z1832,Z1832⟩,⟨(R u113 Z2554 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4103,Z7800,(R u102 Z286 102)⟩,⟨(R u24 Z1158 24),(R Z4985 u90 90),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2115 109),Z6070,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7155,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z460,(R Z4331 u100 100),Z460,Z460⟩,⟨Z1406,Z5143,Z1406,Z1406⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨Z3327,(R (R Z7403 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z575,(R Z4623 u103 103),Z575,Z575⟩,⟨(R u93 Z1581 93),(R Z5436 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3594,(R (R Z7481 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,Z7733,(R u65 Z117 65)⟩,⟨(R u84 Z1018 84),(R Z4877 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1953 102),(R Z5681 u103 103),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2604 113),Z6994,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z4147,Z7833,Z315⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5030 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2170,Z6142,Z2170,Z2170⟩,⟨(R u60 Z3009 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z500,(R Z4390 u103 103),Z500,Z500⟩,⟨(R u60 Z1429 60),(R Z5214 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2258 60),Z6570,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3378,(R (R Z7421 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z607,Z4740,Z607,Z607⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5468 u100 100),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6813,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3644,Z7528,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7596 u64 64),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),(R Z4774 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1762 u100 100),(R Z5534 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2506 113),Z6851,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4012 u100 100),(R Z7762 u64 64),(R u84 Z179 84)⟩,⟨(R u93 Z1077 93),Z4926,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1976 102),(R Z5823 u103 103),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2770 102),(R (R Z7077 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4203 u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1323,(R Z5094 u103 103),Z1323,Z1323⟩,⟨Z2209,Z6278,Z2209,Z2209⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z539,Z4471,Z539,Z539⟩,⟨(R u93 Z1491 93),Z5251,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z6690,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3488,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7689,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4815,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1820,(R (R Z5590 u90 90) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z6871,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,(R Z4071 u90 90),(R Z7781 u64 64),Z261⟩,⟨Z1139,Z4967,Z1139,Z1139⟩,⟨(R u56 Z2038 56),Z6018,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7121,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4314,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1381,(R Z5120 u90 90),Z1381,Z1381⟩,⟨Z2230,(R (R Z6342 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7365,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z559,Z4534,Z559,Z559⟩,⟨(R u93 Z1528 93),Z5298,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6751,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3547,(R (R Z7469 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,Z7709,(R u1 Z89 1)⟩,⟨Z936,Z4843,Z936,Z936⟩,⟨Z1836,(R Z5632 u90 90),Z1836,Z1836⟩,⟨(R u113 Z2558 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z4124,Z7804,Z290⟩,⟨Z1186,(R Z4994 u103 103),Z1186,Z1186⟩,⟨Z2133,Z6090,Z2133,Z2133⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7168,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z470,Z4343,Z470,Z470⟩,⟨Z1410,(R Z5152 u100 100),Z1410,Z1410⟩,⟨Z2246,(R Z6446 u64 64),Z2246,Z2246⟩,⟨Z3335,(R (R Z7408 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z585,Z4650,Z585,Z585⟩,⟨(R u93 Z1591 93),(R Z5444 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3615,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,Z7739,(R u65 Z127 65)⟩,⟨(R u84 Z1025 84),Z4889,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u102 Z1960 102),(R (R Z5709 u100 100) u103 103),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2614 113),Z7017,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z323,(R Z4158 u103 103),(R Z7845 u64 64),Z323⟩,⟨(R u24 Z1215 24),Z5042,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2176,Z6162,Z2176,Z2176⟩,⟨(R u127 Z3043 127),Z7210,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4425 u90 90),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u84 Z1447 84),(R Z5222 u90 90),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 Z2262 60),Z6589,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3412,(R (R Z7436 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z614 u80 80),Z4745,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2469,Z6830,Z2469,Z2469⟩,⟨Z3652,Z7534,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R Z7551 u64 64),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4755 u90 90),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5511 u90 90) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2482,Z6840,Z2482,Z2482⟩⟩,⟨⟨Z141,Z3994,Z7744,Z141⟩,⟨(R (R u84 Z1036 84) u88 88),Z4909,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u102 Z1965 102),(R Z5726 u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7054,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z334,Z4166,Z334,Z334⟩,⟨Z1254,Z5062,Z1254,Z1254⟩,⟨Z2182,Z6198,Z2182,Z2182⟩,⟨(R u60 Z3056 60),Z7252,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z513,(R (R Z4437 u90 90) u103 103),Z513,Z513⟩,⟨(R u29 Z1471 29),Z5230,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6606,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3434,(R (R Z7441 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7604 u64 64),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),Z4799,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1783,(R Z5544 u100 100),Z1783,Z1783⟩,⟨(R u113 Z2511 113),Z6857,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4027,Z7770,(R u1 Z200 1)⟩,⟨(R u24 Z1096 24),Z4932,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1996,Z5966,Z1996,Z1996⟩,⟨(R u56 Z2797 56),Z7082,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4216 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1332,Z5103,Z1332,Z1332⟩,⟨Z2214,(R (R Z6309 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z545,Z4494,Z545,Z545⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6725,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3496,(R (R Z7458 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z7696 u64 64),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4821,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1825,(R (R Z5600 u90 90) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6878,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z4079,Z7788,Z276⟩,⟨(R Z1145 u88 88),Z4973,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2049 56),Z6038,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2927 113),Z7145,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4320 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z5130 u103 103),Z1394,Z1394⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨Z3318,Z7379,Z3318,Z3318⟩⟩,⟨⟨Z564,(R (R Z4560 u100 100) u103 103),Z564,Z564⟩,⟨(R u29 Z1554 29),Z5424,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6774,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3570,(R (R Z7474 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7718,(R u1 Z100 1)⟩,⟨(R u84 Z967 84),Z4853,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1843,Z5656,Z1843,Z1843⟩,⟨(R u49 Z2587 49),Z6948,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z4135,Z7813,Z300⟩,⟨(R Z1196 u88 88),Z5006,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,(R (R Z6110 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7191 u16 16) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z478,(R Z4369 u90 90),Z478,Z478⟩,⟨Z1416,Z5173,Z1416,Z1416⟩,⟨Z2251,Z6538,Z2251,Z2251⟩,⟨Z3352,(R (R Z7414 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z594,Z4675,Z594,Z594⟩,⟨Z1606,(R Z5456 u103 103),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6801,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3632,Z7512,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R Z7565 u64 64),(R u1 Z18 1)⟩,⟨Z671,Z4761,Z671,Z671⟩,⟨(R Z1733 u38 38),(R Z5516 u90 90),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2486 u80 80),Z6844,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3999 u90 90),Z7748,(R Z165 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4914,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u102 Z1969 102),Z5738,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2719 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4171,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1292 93),Z5067,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,(R (R Z6234 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u60 Z3066 60),Z7267,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z524,(R Z4443 u90 90),Z524,Z524⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5239 u90 90) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6630,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3456,(R (R Z7445 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7608,Z35⟩,⟨(R Z771 u80 80),(R Z4803 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1791,(R Z5560 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z6861,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4052,Z7774,(R u65 Z232 65)⟩,⟨Z1102,Z4955,Z1102,Z1102⟩,⟨Z2001,Z5986,Z2001,Z2001⟩,⟨(R u56 Z2841 56),Z7088,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z380,Z4226,Z380,Z380⟩,⟨Z1368,Z5108,Z1368,Z1368⟩,⟨Z2219,(R (R Z6321 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u127 Z3243 127),Z7324,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z550,(R Z4516 u100 100),Z550,Z550⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5270 u100 100),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),Z6734,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3503,(R (R Z7462 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7700,(R u65 Z67 65)⟩,⟨(R Z905 u20 20),(R (R Z4830 u90 90) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1829,(R (R (R Z5609 u90 90) u100 100) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2551 113),Z6887,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4094,Z7797,(R u102 Z283 102)⟩,⟨(R u24 Z1151 24),(R (R Z4981 u90 90) u100 100),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7152,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4327,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R Z5140 u103 103),Z1401,Z1401⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨Z3322,(R (R Z7400 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z569,(R Z4568 u100 100),Z569,Z569⟩,⟨(R u29 Z1565 29),(R Z5432 u90 90),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,(R (R Z6783 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3579,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7726 u64 64),(R u1 Z104 1)⟩,⟨Z979,(R Z4862 u100 100),Z979,Z979⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5665 u100 100),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u49 Z2591 49),Z6956,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z309,Z4142,Z7824,Z309⟩,⟨Z1200,(R Z5015 u100 100),Z1200,Z1200⟩,⟨Z2164,Z6130,Z2164,Z2164⟩,⟨Z2999,(R (R Z7195 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z492,(R Z4381 u100 100),Z492,Z492⟩,⟨(R u60 Z1423 60),Z5210,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2255,Z6558,Z2255,Z2255⟩,⟨Z3372,(R (R Z7418 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z601,Z4737,Z601,Z601⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5465 u100 100) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2457 u16 16),Z6808,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3639,Z7524,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,Z7590,(R u65 Z22 65)⟩,⟨Z714,Z4770,Z714,Z714⟩,⟨(R u102 Z1755 102),Z5526,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2500 49),Z6848,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4009 u100 100),(R Z7753 u64 64),(R u84 Z173 84)⟩,⟨Z1065,Z4923,Z1065,Z1065⟩,⟨(R u102 Z1973 102),(R Z5769 u100 100),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7074 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z352 u103 103),Z4196,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1317,Z5090,Z1317,Z1317⟩,⟨Z2197,Z6262,Z2197,Z2197⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z530,(R Z4451 u90 90),Z530,Z530⟩,⟨(R u93 Z1487 93),Z5247,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6662,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,(R (R Z7449 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7615,(R u1 Z39 1)⟩,⟨Z776,Z4808,Z776,Z776⟩,⟨(R Z1815 u100 100),Z5572,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2519 113),Z6865,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z249,Z4065,Z7778,Z249⟩,⟨(R u24 Z1111 24),Z4960,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2035,Z6002,Z2035,Z2035⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7093,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4234,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1376,(R Z5116 u90 90),Z1376,Z1376⟩,⟨Z2224,(R (R Z6334 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7351,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z556,Z4526,Z556,Z556⟩,⟨(R u29 Z1508 29),(R Z5286 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6743,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3522,(R (R Z7466 u16 16) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z7706,(R u65 Z71 65)⟩,⟨(R u84 Z921 84),Z4838,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1833,(R (R Z5625 u90 90) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z4104,Z7801,Z287⟩,⟨Z1160,(R Z4986 u90 90),Z1160,Z1160⟩,⟨(R u109 Z2116 109),Z6074,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2952 62),Z7156,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z462,(R Z4332 u100 100),Z462,Z462⟩,⟨Z1407,(R (R Z5149 u100 100) u103 103),Z1407,Z1407⟩,⟨Z2243,Z6434,Z2243,Z2243⟩,⟨Z3328,(R (R Z7404 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z579,(R Z4627 u103 103),Z579,Z579⟩,⟨(R u93 Z1582 93),(R Z5437 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2393 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3596,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3975,Z7734,(R u65 Z118 65)⟩,⟨(R u84 Z1019 84),(R Z4878 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1954 102),(R Z5682 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2605 113),Z6995,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,(R Z4150 u100 100),Z7834,Z318⟩,⟨(R u24 Z1209 24),(R Z5031 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2171,Z6146,Z2171,Z2171⟩,⟨(R u127 Z3037 127),(R (R Z7200 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z503,Z4401,Z503,Z503⟩,⟨(R u60 Z1432 60),Z5215,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2259 60),Z6574,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3382,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z611,(R Z4741 u100 100),Z611,Z611⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5481 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6815,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3645,(R Z7530 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,Z7597,(R u65 Z26 65)⟩,⟨(R Z721 u80 80),(R Z4776 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6853,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4019 u103 103),Z7763,(R u84 Z181 84)⟩,⟨(R u93 Z1082 93),(R Z4927 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1982,Z5838,Z1982,Z1982⟩,⟨(R u102 Z2779 102),(R (R Z7078 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z357,Z4206,Z357,Z357⟩,⟨Z1327,Z5095,Z1327,Z1327⟩,⟨Z2210,(R Z6290 u64 64),Z2210,Z2210⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7300 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z541,(R Z4483 u103 103),Z541,Z541⟩,⟨(R u93 Z1493 93),Z5252,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6694,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3489,(R (R Z7453 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,Z7691,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4816 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,(R Z5591 u90 90),Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z6873 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z264,(R Z4072 u90 90),Z7782,Z264⟩,⟨Z1140,Z4968,Z1140,Z1140⟩,⟨Z2039,Z6022,Z2039,Z2039⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7127 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4316,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1382,(R Z5121 u90 90),Z1382,Z1382⟩,⟨Z2231,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2231,Z2231⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7370,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z560,Z4535,Z560,Z560⟩,⟨(R u93 Z1529 93),(R Z5418 u90 90),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z6755,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3553,(R (R Z7470 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,Z7712,(R u1 Z90 1)⟩,⟨(R Z957 u20 20),Z4844,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1837,(R Z5633 u90 90),Z1837,Z1837⟩,⟨Z2575,(R (R Z6940 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u102 Z291 102),Z4130,Z7805,(R u102 Z291 102)⟩,⟨Z1187,Z4996,Z1187,Z1187⟩,⟨Z2136,Z6094,Z2136,Z2136⟩,⟨(R u60 Z2962 60),(R (R Z7173 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z471,Z4344,Z471,Z471⟩,⟨Z1411,(R Z5165 u103 103),Z1411,Z1411⟩,⟨Z2247,Z6494,Z2247,Z2247⟩,⟨Z3337,(R (R Z7409 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z588 u16 16),Z4651,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5447,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3616,(R (R Z7486 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R Z7740 u64 64),(R u65 Z128 65)⟩,⟨(R u84 Z1029 84),Z4904,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u102 Z1961 102),(R Z5710 u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2615 113),(R Z7026 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,(R Z4159 u103 103),(R Z7847 u64 64),Z328⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5058,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2177,(R Z6166 u64 64),Z2177,Z2177⟩,⟨(R u127 Z3044 127),Z7219,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4426 u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u84 Z1456 84),Z5224,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2269,Z6590,Z2269,Z2269⟩,⟨Z3417,(R (R Z7437 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z616 u80 80),Z4746,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5489,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2472,Z6831,Z2472,Z2472⟩,⟨Z3653,Z7535,Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36375 ok36375)
