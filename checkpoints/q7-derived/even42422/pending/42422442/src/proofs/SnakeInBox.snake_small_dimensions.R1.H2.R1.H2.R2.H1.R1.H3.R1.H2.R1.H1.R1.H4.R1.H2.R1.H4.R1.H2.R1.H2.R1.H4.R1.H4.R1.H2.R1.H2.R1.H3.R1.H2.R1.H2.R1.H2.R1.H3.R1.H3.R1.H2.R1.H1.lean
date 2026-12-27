import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s30336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 8707601874500905631764) (lf 57349)) (node (lf 25841409253391) (lf 1008901980485435422) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 9371846814931498893376) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 127553751547992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13355901063) (lf 105564055535646) (lf 101165136543766) (lf 13355901063)) (node (lf 100617327796375) (lf 864790088797028392) (lf 100617327796375) (lf 100617327796375)) (node (lf 990909030104334484) (lf 698139315229851656) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641205973) (lf 9002749773083725561864) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3556941843) (lf 1008913530592428078) (lf 828753596807315494) (lf 3556941843)) (node (lf 16980091061) (lf 7379517379178834346028) (lf 16980091061) (lf 16980091061)) (node (lf 761941) (lf 1130512367651176462) (lf 761941) (lf 761941)) (node (lf 1139548161054703804) (lf 6789140486433576091660) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88253503491431971867082756) (lf 136353133649996) (lf 8560181070686570725444) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 7896125293534955274286) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 882796796832153638) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 7231862345302922264590) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3309929) (lf 9002839851673342902292) (lf 1597575)) (node (lf 1581231) (lf 136351656099870) (lf 1581231) (lf 1581231)) (node (lf 7449698375) (lf 9371954901322555981888) (lf 7449698375) (lf 7449698375)) (node (lf 139104127393965) (lf 16846225512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 16643547166) (lf 114359276273686) (lf 11476770955)) (node (lf 1405158271937331252) (lf 900825483422728232) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116164807) (lf 1044920334828765192) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 107761266884616) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256632915856606773254) (lf 1144013269854871604) (lf 8560181054193896308774) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 8265042159511796252716) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 1130504671472320532) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 8781478918390379118604) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952352403462) (lf 1144030862041055299) (lf 936857580050448454) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 7822239241346715402292) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 882806692436803640) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 91268994875406) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1071938082557329428) (lf 4630683653)) (node (lf 31339638464533) (lf 1144024264971190302) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1117015866312753224) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 7305541231908302716936) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891447050372) (lf 116561319460904) (lf 8781397866791225835556) (lf 918828891447050372)) (node (lf 1007679) (lf 136353132675112) (lf 1007679) (lf 1007679)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 127552476479496) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12416376969) (lf 963875879145463872) (lf 9003056034351061729318) (lf 12416376969)) (node (lf 581699) (lf 1117010366875484204) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 747682760361295894) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326217) (lf 9002947933666353479692) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999397) (lf 139654621061246) (lf 134153707094086) (lf 57728185999397)) (node (lf 114912455614601) (lf 1117015864970575924) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 8707754993589701623822) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 107214061027363) (lf 6789149499130388987926) (lf 2617319431)) (node (lf 1499191) (lf 136354475016222) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 1117010369559838804) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 7305577260705321746440) (lf 16577880275) (lf 16577880275))) (node (node (lf 11678113926) (lf 954857684640227372) (lf 8707755005684329529380) (lf 11678113926)) (node (lf 2056347) (lf 7822203208151649861676) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130538755796418572) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933496) (lf 6051198665889813790732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1288081174635470870) (lf 963880277192015907) (lf 936849883469054008) (lf 1288081174635470870)) (node (lf 117111747322053) (lf 8264961095818015064110) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1130538756467507222) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 8559955861018387841038) (lf 3440925) (lf 3440925))) (node (node (lf 59926403915789) (lf 864785690750451742) (lf 15570108504) (lf 59926403915789)) (node (lf 15772246155) (lf 1117004869988352054) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915977) (lf 1130531063107223622) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457359) (lf 6051207677487115059220) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286727) (lf 3408225) (lf 7674593213570546450452) (lf 286727)) (node (lf 11142328850567594819598) (lf 864790088797028382) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 1117004870659440704) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 138005084799064) (lf 15906726061) (lf 15906726061))) (node (node (lf 4899020807) (lf 109964249595934) (lf 8781532967083465801750) (lf 4899020807)) (node (lf 135801968320663) (lf 1008905279020367912) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 738675560167014408) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461493) (lf 7674593206973476683784) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182981059645083369476) (lf 864790095440904244) (lf 101166210285606) (lf 10182981059645083369476)) (node (lf 4362592311) (lf 1116992774689177644) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130531059349127182) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 9002749775282748817420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499013) (lf 1144026463994478659) (lf 936856480538820676) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 9371864819434403758126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 936839992360697894) (lf 6778560549) (lf 6778560549)) (node (lf 3457321) (lf 8781388847497343172622) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3244397) (lf 882786896731209748) (lf 1335443)) (node (lf 3691421747) (lf 918839882200645662) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054862) (lf 7822338331533634011208) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 69826438324271) (lf 16846258284) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155085) (lf 139646432993310) (lf 1098960780235833366) (lf 1155085)) (node (lf 136901614297269) (lf 136352327270440) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 1130534357481406472) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538391) (lf 9002902895471056437256) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256777044239291965446) (lf 954863187500105782) (lf 9076689888258703278118) (lf 10256777044239291965446)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1130517865612050452) (lf 778271) (lf 778271)) (node (lf 3318163) (lf 882782498684698636) (lf 3318163) (lf 3318163))) (node (node (lf 819750800901554310) (lf 1135024764781297750) (lf 9076734941847163109446) (lf 819750800901554310)) (node (lf 57730333745221) (lf 8265006135112823734324) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 936849887965347896) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 828740402667782158) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 9003056024455457079316) (lf 11074084997)) (node (lf 93091568025198314593337364) (lf 136353132675102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 1144050658216755272) (lf 15101206733) (lf 15101206733)) (node (lf 1958121) (lf 8707493781512778776584) (lf 1958121) (lf 1958121))) (node (node (lf 2080497675) (lf 123151745310760) (lf 7305739405685070168100) (lf 2080497675)) (node (lf 1548459) (lf 136353669611560) (lf 1548459) (lf 1548459)) (node (lf 1549291054346960968) (lf 891797947766325260) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9372063017957968363702) (lf 5460875833932270125068) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1515657) (lf 1008913531800387648) (lf 882806687940509752) (lf 1515657)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 882790749182656534) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1062926485121859596) (lf 3457297) (lf 3457297))) (node (node (lf 3154485291) (lf 98959536488478) (lf 1098992666073038928) (lf 3154485291)) (node (lf 128106595131529) (lf 7379562420672666271798) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1044942876092203076) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 936826793724870670) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 16644333635) (lf 747680007421476886) (lf 4764852231)) (node (lf 65424767508503) (lf 139654620758046) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 1144050659022061652) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 7231799291609604079624) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5435940873) (lf 1008913530458210348) (lf 108862657576996) (lf 5435940873)) (node (lf 4362575917) (lf 9297942734051098345516) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130485979371716622) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 7674512144379207122956) (lf 1040507) (lf 1040507))) (node (node (lf 1835200) (lf 136352864952392) (lf 1044936275599753272) (lf 1835200)) (node (lf 117111478853765) (lf 7896071250339426730030) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 828752499644497956) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 6124994650483552600078) (lf 3359007) (lf 3359007))) (node (node (lf 11068532865973856059404) (lf 963864884028997662) (lf 16375513176) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 1130538759688732742) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424597) (lf 7305586274501646270484) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 8781397857995132813332) (lf 1106053)) (node (lf 11745419407) (lf 1008905279020367902) (lf 11745419407) (lf 11745419407)) (node (lf 8707800064226900869260) (lf 1117009268706017344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 2056280) (lf 15906676941) (lf 15906676941))) (node (node (lf 13490004101) (lf 116559171977246) (lf 891795195497594902) (lf 13490004101)) (node (lf 9076626847213796245654) (lf 900819985864507432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618382004) (lf 91268592222216) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295670933) (lf 954870335466537012) (lf 8560172046994641551398) (lf 14295670933)) (node (lf 4228309039) (lf 7822284272944942678060) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 10403037198) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678910) (lf 7674593209172499939340) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1026919682161262724) (lf 1008922875703066708) (lf 1044942872669519940) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 8265105211006091182126) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 1044926383417786406) (lf 15638241445) (lf 15638241445)) (node (lf 3375405) (lf 7231871352502177021966) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3482023) (lf 891794095985967124) (lf 872488965)) (node (lf 12148170899) (lf 1135012667535654942) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 9298077857433082495048) (lf 5436448841) (lf 5436448841)) (node (lf 13503584176538450182190) (lf 16846323828) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 368653) (lf 98966985670696) (lf 9076843001849941131286) (lf 368653)) (node (lf 12953526453) (lf 954873077803057192) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 1130538755527983112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204444672183) (lf 8560226073697495678984) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429905047) (lf 1144014371850010678) (lf 8707800042780114944038) (lf 14429905047)) (node (lf 175926223028284) (lf 9298077842039919706156) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587351) (lf 1130533258775068692) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 107761535320076) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 136354475827296) (lf 1098987168514900038) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 8265042163909842763828) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 1130531062167699512) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 7305793436785970806798) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 6125057705276382412822) (lf 13221601413)) (node (lf 134702859460757) (lf 1008922871206674462) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 9298113888429124780108) (lf 5839167571) (lf 5839167571)) (node (lf 1941713) (lf 6124958618387998687240) (lf 1941713) (lf 1941713))) (node (node (lf 253967) (lf 139648916504616) (lf 101166076067876) (lf 253967)) (node (lf 1564843) (lf 136354475016232) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 85221547114508) (lf 1007711) (lf 1007711)) (node (lf 9372058511608756486326) (lf 6789041407241773760524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6241296397) (lf 1135012667535679552) (lf 9002893914660080746552) (lf 6241296397)) (node (lf 46734412161093) (lf 9372080991117006307372) (lf 46734412161093) (lf 46734412161093)) (node (lf 843811) (lf 137998776336406) (lf 843811) (lf 843811)) (node (lf 3293461) (lf 127552744914956) (lf 3293461) (lf 3293461))) (node (node (lf 11611234443) (lf 112155286634526) (lf 9003056057440805912656) (lf 11611234443)) (node (lf 1044945627757707400) (lf 1116998272918487094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621353597059760200) (lf 1130537660042870852) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342663) (lf 1044913185855569934) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 107213926793246) (lf 9076545764274534137878) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 900814488306286632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 9371954913417183887446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028083) (lf 8559964864919107715080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 149538950201356) (lf 1144008874291871788) (lf 11006574628) (lf 149538950201356)) (node (lf 499765) (lf 7527082324569524437036) (lf 499765) (lf 499765)) (node (lf 1663131) (lf 747675611723776014) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 6124994649384040972300) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 954875276826345539) (lf 12348751928) (lf 352291)) (node (lf 8412634141899923931268) (lf 9371810776238875213870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 90170356072484) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 675618015336906766) (lf 3490079) (lf 3490079))) (node (node (lf 12684992677) (lf 1144008871808172062) (lf 12684992677) (lf 12684992677)) (node (lf 100344237589254090412032012) (lf 9371954895824997842998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1044949473161969744) (lf 15906726091) (lf 15906726091)) (node (lf 3178841) (lf 8707538824106122330132) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 828743701202665492) (lf 1597573)) (node (lf 16040452239) (lf 900819985864507422) (lf 16040452239) (lf 16040452239)) (node (lf 7449747531) (lf 9298122889031309770816) (lf 7449747531) (lf 7449747531)) (node (lf 15906480301) (lf 1099005862830047336) (lf 15906480301) (lf 15906480301))) (node (node (lf 5033271307) (lf 123151745310750) (lf 108861718052886) (lf 5033271307)) (node (lf 35737953558581) (lf 1008906378532012072) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 936833943771676680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371475) (lf 1008913530995081268) (lf 9076680881059448520742) (lf 47830836371475)) (node (lf 8523341871) (lf 9298023798844391161900) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 738675560972320788) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 7305739392490930634764) (lf 3162371) (lf 3162371))) (node (node (lf 30239724199943) (lf 136353669611587) (lf 9003056050843736145988) (lf 30239724199943)) (node (lf 57729796874311) (lf 1117015864567922734) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1098969578946330662) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 8560036925811680657422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 8560226080294565445652) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 963880277192015902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663625) (lf 8265105225299742343240) (lf 663625) (lf 663625)) (node (lf 16040911023) (lf 6051162634893771505672) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 109964249595944) (lf 7305658340891777351716) (lf 112711552835723)) (node (lf 516157) (lf 1135017065582231592) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 1130481581190922252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 1107960283043397640) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659209) (lf 918839882200670272) (lf 114360350015526) (lf 10134659209)) (node (lf 1581245) (lf 1117009267363840044) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 1107970730417373204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3383707) (lf 8781541968785162420236) (lf 3383707) (lf 3383707))) (node (node (lf 31338833174537) (lf 1144037461594194016) (lf 9003056051943247773766) (lf 31338833174537)) (node (lf 114912455614661) (lf 1117004869854134324) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1130537659237564472) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 107761669537806) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 738672808166719510) (lf 7231862348606289805445)) (node (lf 9002857885867424759956) (lf 1008923970718318622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 9371954907919625748556) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 8559928836122088685576) (lf 7986913395) (lf 7986913395))) (node (node (lf 95667109314694) (lf 864785697394393132) (lf 8707745998485074772004) (lf 95667109314694)) (node (lf 1466523) (lf 139654620758056) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130533258238197772) (lf 1810643) (lf 1810643)) (node (lf 136905641238713) (lf 639588118806249484) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1279072875734794252) (lf 918844280247222339) (lf 8560181064089500958776) (lf 1279072875734794252)) (node (lf 97926090784102505085681668) (lf 7084369475098456277038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 1130534358420930582) (lf 1925349) (lf 1925349)) (node (lf 3293463) (lf 6124985643284297842702) (lf 3293463) (lf 3293463))) (node (node (lf 15771984011) (lf 139646432772126) (lf 135253889826896) (lf 15771984011)) (node (lf 876619) (lf 8265042165009354391606) (lf 876619) (lf 876619)) (node (lf 1621353597059530792) (lf 16845930564) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3457357) (lf 9530179598) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 98966985670686) (lf 828744800714293270) (lf 10134610055)) (node (lf 135802505339063) (lf 1144008871808172072) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 698134917183275016) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 6789140484234552836104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 864786790463569966) (lf 127554355527716) (lf 3422724115)) (node (lf 1024061) (lf 1116991675177533484) (lf 1024061) (lf 1024061)) (node (lf 6510321741) (lf 882790748645785614) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050138345532) (lf 675616915825278988) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 1008918477656555596) (lf 130854232637496) (lf 1400995)) (node (lf 5839069255) (lf 8265042160611307880494) (lf 5839069255) (lf 5839069255)) (node (lf 7315726437) (lf 16845668388) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 9076473702282449567758) (lf 3260709) (lf 3260709))) (node (node (lf 15906218125) (lf 900815587817930782) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082885) (lf 7896107289032050409536) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1130537660848177232) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342681) (lf 7231862348601457147924) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 6789149498030877360148) (lf 155653)) (node (lf 61026049777679) (lf 136351119163422) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 138004279394392) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13356032135) (lf 105557613084702) (lf 7305793441184017317910) (lf 13356032135)) (node (lf 135801968418983) (lf 900818886352863272) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 1130484879457419272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205941) (lf 90169080578056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704425491) (lf 1135002774548742190) (lf 8560118003799113007142) (lf 5704425491)) (node (lf 16980091053) (lf 7527091331768779194412) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 936833944174329870) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 7231862344203410636812) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88255274378863047984037892) (lf 1135019267223158860) (lf 9002902928456405270596) (lf 88255274378863047984037892)) (node (lf 1035945575462789314) (lf 8265060175009817395246) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 1130511269750145062) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 7305649321597894688782) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3342697) (lf 101165002326036) (lf 1204363)) (node (lf 1581229) (lf 1135007169977434142) (lf 1581229) (lf 1581229)) (node (lf 7449698319) (lf 1135043458425126976) (lf 7449698319) (lf 7449698319)) (node (lf 9298226494919463764140) (lf 1130534364192292972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 138549404860446) (lf 1044917583902081046) (lf 13624254603)) (node (lf 1405154423445291048) (lf 918839882200645672) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 118211661586583) (lf 1130531058946473992) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390070) (lf 7674737322161552801800) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10256777031044682629126) (lf 864791194952532022) (lf 8707755006783841157158) (lf 10256777031044682629126)) (node (lf 17114325175) (lf 1117002670293975084) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 882790749048438804) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 101164465455116) (lf 3260675) (lf 3260675))) (node (node (lf 100617059360903) (lf 1144030866671910996) (lf 8560226107782356140102) (lf 100617059360903)) (node (lf 48933703852101) (lf 8264961099116549947444) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 1130511270958104632) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 7231952417295469838350) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 1098959680724205588) (lf 4630814725)) (node (lf 64325255864357) (lf 954875276826345502) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 9298167929425630068808) (lf 6510223433) (lf 6510223433)) (node (lf 16040960233) (lf 7674476113383164837896) (lf 16040960233) (lf 16040960233))) (node (node (lf 112161729912970) (lf 117660831105064) (lf 9002758795676143108132) (lf 112161729912970)) (node (lf 11585104751533025017898) (lf 1135019264605519912) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12691792317210438565960) (lf 1130504670935449612) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310192311) (lf 9076870015751124008968) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220745) (lf 1008911876090232867) (lf 127554489745446) (lf 1220745)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 1130494776001740822) (lf 15101321425) (lf 15101321425)) (node (lf 3358987) (lf 9076734909961325903884) (lf 3358987) (lf 3358987))) (node (node (lf 57727112224777) (lf 1144052854756982908) (lf 1044949469739286608) (lf 57727112224777)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1130517868833275972) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 8781541969884674048014) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 107214463729699) (lf 7231871356900223533078) (lf 4764803079)) (node (lf 34638441930775) (lf 1135030259721961502) (lf 34638441930775) (lf 34638441930775)) (node (lf 64327135158293) (lf 1117015867118059604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 666607517547266056) (lf 16577880243) (lf 16577880243))) (node (node (lf 95667109314694) (lf 963864884028997667) (lf 8781541981979301953572) (lf 95667109314694)) (node (lf 9224227824150015983770) (lf 7895990184446622285868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 10403020812) (lf 1827019) (lf 1827019)) (node (lf 136905708339384) (lf 6124985642184786214924) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1288081174635470862) (lf 963880282359513160) (lf 8560226100085774745656) (lf 1288081174635470862)) (node (lf 125907840344261) (lf 9371765740242601426990) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 16845553686) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 8707529813608332689422) (lf 3473693) (lf 3473693))) (node (node (lf 11068316684945203691532) (lf 900814488306286622) (lf 1071986461069115480) (lf 11068316684945203691532)) (node (lf 1053954476615417994) (lf 9298077847537477845046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712016101) (lf 1130533262130511942) (lf 16712016101) (lf 16712016101)) (node (lf 3539279) (lf 6124994653782087483412) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 548871) (lf 3473761) (lf 747678907909849108) (lf 548871)) (node (lf 11745452199) (lf 900818886352863262) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 9298077853035035983936) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 138005219033176) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 4899282953) (lf 112161125400606) (lf 9076680872263355498518) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 136351521865768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 747672310840082440) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12147925139) (lf 900818892459933748) (lf 7305793449980110340134) (lf 12147925139)) (node (lf 4362592303) (lf 9297978762848117375020) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130533258372415502) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 9076536751577721241612) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 810742502000967812) (lf 1144026468625399884) (lf 8560226106682844512324) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 7896161322331974303790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1130517866820010022) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 9076536752677232869390) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3260781) (lf 8560172037099036901396) (lf 1597587)) (node (lf 3691405331) (lf 954868679756480542) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407022094) (lf 7896125307828606435400) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449960495) (lf 1130537662861443182) (lf 7449960495) (lf 7449960495))) (node (node (lf 106507) (lf 94568939094056) (lf 10067050518) (lf 106507)) (node (lf 12953526455) (lf 1135012667535654952) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 1098963530357309448) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775538359) (lf 9076689871766028861448) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12282159251) (lf 1008906378532118582) (lf 108862791794726) (lf 12282159251)) (node (lf 1441187619047702584) (lf 7896125292435443646508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523603999) (lf 137998642118676) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 8560172032700990390284) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981531652258) (lf 1144031961552699427) (lf 114362497499206) (lf 1035927981531652258)) (node (lf 48933166948361) (lf 1116998272784269364) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 101165472350264) (lf 7986864231) (lf 7986864231)) (node (lf 3359035) (lf 8560117990604973473806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 127553281785876) (lf 13221568645)) (node (lf 134702322573477) (lf 1135019264605519902) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 1958097) (lf 9076428662987640897544) (lf 1958097) (lf 1958097))) (node (node (lf 122891) (lf 123158389325864) (lf 828752497295687716) (lf 122891)) (node (lf 1548443) (lf 1135023662652096552) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 1130512367516958732) (lf 778333) (lf 778333)) (node (lf 9372063017957968232630) (lf 5534662810227242549260) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 101165137297544) (lf 136352328081472) (lf 8560172056890246201400) (lf 101165137297544)) (node (lf 1663171) (lf 9371954890327439704108) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 1130511268676403222) (lf 827459) (lf 827459)) (node (lf 3178773) (lf 1071933684510818316) (lf 3178773) (lf 3178773))) (node (node (lf 7181033515) (lf 100059182333982) (lf 1107999865461997648) (lf 7181033515)) (node (lf 128107132035209) (lf 7527136373262611120182) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1130531062973005892) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 8560226076996030562318) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 10939072542) (lf 8560036930209727168534) (lf 2617434119)) (node (lf 30239992635415) (lf 1144052852273938462) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 9372081013107238862932) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300565) (lf 7305586267904576503816) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5435924489) (lf 136350985904172) (lf 114360215797796) (lf 5435924489)) (node (lf 532541) (lf 9371729710346070769708) (lf 532541) (lf 532541)) (node (lf 2056403) (lf 738675560569667598) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 8559955859918876213260) (lf 2072827) (lf 2072827))) (node (node (lf 1335331) (lf 136352864206915) (lf 1071957873766629432) (lf 1335331)) (node (lf 125908377247941) (lf 8265006131814288850990) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 7231799294908138962958) (lf 3408159) (lf 3408159))) (node (node (lf 11068532865973856010252) (lf 1008900880973791262) (lf 134155988795496) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 1117010367546572854) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 13288824902) (lf 7449976939) (lf 7449976939)) (node (lf 3539285) (lf 7674521155976508391444) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 7231952420594004721684) (lf 1138821)) (node (lf 16040452263) (lf 136351521865758) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132620) (lf 9298113881832055013440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 1130533264412213352) (lf 15906676909) (lf 15906676909))) (node (node (lf 109960357789828) (lf 116553870237726) (lf 8560181045397803286550) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 918834384642424872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295)) (node (lf 9150688575524852891828) (lf 7674674271766769500168) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 963869287243235380) (lf 8707745999584586399782) (lf 954862087049461892)) (node (lf 4228309023) (lf 7896071249239915102252) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 16845488142) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443547838) (lf 8560036924712169029644) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 1062957271447437380) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1117010367009701934) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1130531060959739942) (lf 16443613413) (lf 16443613413)) (node (lf 3391789) (lf 7305658328797149446158) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 8560181044298291658772) (lf 1409359877)) (node (lf 16308936883) (lf 1144019866924613662) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 7896161336625625464904) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 16846340214) (lf 17114718443) (lf 17114718443))) (node (node (lf 630797) (lf 100060054863912) (lf 9076897045045469675542) (lf 630797)) (node (lf 16711622837) (lf 963880277192015912) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951382) (lf 10402988040) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440087) (lf 9076734907762302648328) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118209782145171) (lf 900825489529700416) (lf 8781587019075087368230) (lf 118209782145171)) (node (lf 175926223028280) (lf 9371864818334892130348) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7674737324360576057356) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174565) (lf 1135030262339436640) (lf 1107994367903858758) (lf 31338833174565)) (node (lf 57729796874249) (lf 1117002670830846004) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1130533261190987832) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 882783598196326414) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 6789140491931134230550) (lf 11074183301)) (node (lf 134702322458773) (lf 136353669611550) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 9371909871923351961676) (lf 14430150867) (lf 14430150867)) (node (lf 1908945) (lf 6789041405042750504968) (lf 1908945) (lf 1908945))) (node (node (lf 385039) (lf 878297596391964716) (lf 7305793448880598712356) (lf 385039)) (node (lf 1564827) (lf 1135030259721961512) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 137998105247756) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 7231763265011608305676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 156134677839884) (lf 1144019869408149568) (lf 9076680890955053170744) (lf 156134677839884)) (node (lf 55531042086981) (lf 7084360467899201519662) (lf 55531042086981) (lf 55531042086981)) (node (lf 942147) (lf 1044920335768289302) (lf 942147) (lf 942147)) (node (lf 3162391) (lf 134149814779916) (lf 3162391) (lf 3162391))) (node (node (lf 15772000427) (lf 123151745089566) (lf 9076843033735778336848) (lf 15772000427)) (node (lf 1044949476249747592) (lf 9298023804341949300790) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621353597059760168) (lf 1107993270875504708) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3457353) (lf 1062927584633487374) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 95668450738206) (lf 91269531746326) (lf 10134560903)) (node (lf 101717107957911) (lf 918828887084204072) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 1144050659156279382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 8781325793804024987656) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 149538950201352) (lf 819750800632234030) (lf 8707908128071660404772) (lf 149538950201352)) (node (lf 8389107765) (lf 7822230229749414133804) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130494775464869902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 7231799293808627335180) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 954875284275494988) (lf 9003056044246666379320) (lf 417827)) (node (lf 8412670170696942895236) (lf 7527172397661583638574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 1044925283906158628) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 8559964868217642598414) (lf 3522847) (lf 3522847))) (node (node (lf 11611185293) (lf 810743593928343582) (lf 11611185293) (lf 11611185293)) (node (lf 100344827885064449117683724) (lf 1135043457754038326) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 1130531063778312272) (lf 15906726059) (lf 15906726059)) (node (lf 3211609) (lf 9002686729286012026900) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 8560117993903508357140) (lf 1138823)) (node (lf 8781505959233624260750) (lf 918834384642424862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 9371909865326282195008) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033287691) (lf 123158389325854) (lf 936831191771381782) (lf 5033287691)) (node (lf 31339772813353) (lf 136351656099880) (lf 31339772813353) (lf 31339772813353)) (node (lf 103366625961301253300994070) (lf 1130517864806744072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 7674728314962298044424) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 30238650327047) (lf 136351522775092) (lf 107763280150566) (lf 30238650327047)) (node (lf 8523341855) (lf 9371810775139363586092) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 747682760227078164) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 7674674273965792755724) (lf 3187075) (lf 3187075))) (node (node (lf 56628540203047) (lf 136353670520916) (lf 127556503011396) (lf 56628540203047)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1130537658029604902) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 8707610878401625505806) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483134469) (lf 3309943) (lf 8707800032884510294036) (lf 2483134469)) (node (lf 1482805) (lf 1008916274136809502) (lf 1482805) (lf 1482805)) (node (lf 794705) (lf 1117010368754532424) (lf 794705) (lf 794705)) (node (lf 17114718383) (lf 6124949611188743929864) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835717) (lf 112161125400616) (lf 7674593222366639472676) (lf 112711552835717)) (node (lf 499755) (lf 1144024264971190312) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 698139315498287116) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 9127526408) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416376981) (lf 954868685058244672) (lf 1044926379995103270) (lf 12416376981)) (node (lf 1581241) (lf 9298113870836938735660) (lf 1581241) (lf 1581241)) (node (lf 1585320401457348696) (lf 1130538756333289492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178761) (lf 108861046964236) (lf 3178761) (lf 3178761))) (node (node (lf 57728185999399) (lf 1144037459110920259) (lf 9076843028238220197958) (lf 57728185999399)) (node (lf 128106595147973) (lf 9298077846437966217268) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1130538758749208632) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 7674737325460087685134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506559) (lf 8560027923010472411158) (lf 1105927)) (node (lf 9002839869819446395028) (lf 136353803845662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1135043459230433356) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 9076437670186895654920) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597698182) (lf 900827139401121836) (lf 8781532974780047196196) (lf 9597698182)) (node (lf 2056371) (lf 6641611587432091074604) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1098963530625744908) (lf 1810635) (lf 1810635)) (node (lf 136905708437736) (lf 8559928838321111941132) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 34636696838159) (lf 918844288233209928) (lf 9002902921859335503928) (lf 34636696838159)) (node (lf 97926681079912863791333380) (lf 7379517380278345973806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1098963531296833558) (lf 1990885) (lf 1990885)) (node (lf 3326231) (lf 6789068429939049660430) (lf 3326231) (lf 3326231))) (node (node (lf 8633859947400709554314) (lf 783720896249823262) (lf 1071984262045827160) (lf 8633859947400709554314)) (node (lf 614411) (lf 1117002670965063734) (lf 614411) (lf 614411)) (node (lf 1621353596925313064) (lf 1130517868967493702) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3539277) (lf 9076842997451894620174) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208351879) (lf 98960543219742) (lf 8560117995003019984918) (lf 11208351879)) (node (lf 101717107859607) (lf 900815587817930792) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028069) (lf 7305649318299359805448) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 918829986596020270) (lf 7231952430489609371686) (lf 14161207443)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1130511268139532302) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 8559964867118130970636) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 1008918473160097859) (lf 134152767569976) (lf 1466531)) (node (lf 4899528711) (lf 1117002670428192814) (lf 4899528711) (lf 4899528711)) (node (lf 7852597349) (lf 828753601303609382) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 82472901722126) (lf 3309861) (lf 3309861))) (node (node (lf 130303739076749) (lf 918829986595848222) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1130538760359821392) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 7305649324896429572116) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7231871355800711905300) (lf 548869)) (node (lf 11142112669538808283150) (lf 1135002771930857502) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323533) (lf 7896125303430559924288) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484331) (lf 138004547862616) (lf 16980484331) (lf 16980484331))) (node (node (lf 1122313) (lf 109962102112286) (lf 8560172038198548529174) (lf 1122313)) (node (lf 105015642742935) (lf 918833285130780712) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 698140414741495816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641074869) (lf 6789149491433807593480) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3556941829) (lf 1144009973803499566) (lf 8781478932684030279718) (lf 3556941829)) (node (lf 1135012671898681516) (lf 7822239236948668891180) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761933) (lf 85221681332238) (lf 761933) (lf 761933)) (node (lf 1139548160517701820) (lf 7305649320498383061004) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274414891845003001860) (lf 1135019264605519939) (lf 9076689904751377694788) (lf 88255274414891845003001860)) (node (lf 963880284776317062) (lf 1117004869451481134) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 891803996086911014) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 738668410120208398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3178861) (lf 7305793440084505690132) (lf 1335435)) (node (lf 12886327468) (lf 1144014369366392862) (lf 12886327468) (lf 12886327468)) (node (lf 7449665551) (lf 1144050657679884352) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 138546787147806) (lf 1062931982679998486) (lf 13624270987)) (node (lf 1405158271937331240) (lf 954868679756480552) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 135804116164759) (lf 1130533257969762312) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 891787498916200456) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10256777044239291965458) (lf 864791188510081078) (lf 8781541983078813581350) (lf 10256777044239291965458)) (node (lf 17114325167) (lf 9298059827641410191404) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1130511268542185492) (lf 6376054815) (lf 6376054815)) (node (lf 3285391) (lf 7305793435686459179020) (lf 3285391) (lf 3285391))) (node (node (lf 127005875364007) (lf 1008923970718318659) (lf 8781587036667273412678) (lf 127005875364007)) (node (lf 57729796874309) (lf 7379562419573154644020) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 891813891691561016) (lf 7986815079) (lf 7986815079)) (node (lf 3178809) (lf 7305739393590442262542) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9932832788) (lf 9463472261)) (node (lf 64325255864341) (lf 963882476215304222) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 9371954905720602493000) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958125) (lf 630578720528236552) (lf 1958125) (lf 1958125))) (node (node (lf 112161729912964) (lf 123151745089571) (lf 91270471270436) (lf 112161729912964)) (node (lf 1564861) (lf 963886874261880872) (lf 1564861) (lf 1564861)) (node (lf 1549287205854937160) (lf 882790748511567884) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135805189939383) (lf 130851011411976) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1515669) (lf 1008911880586788928) (lf 7305793459875714990136) (lf 1515669)) (node (lf 680003) (lf 9371909854331165917228) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 828747553654112278) (lf 15101305041) (lf 15101305041)) (node (lf 3375377) (lf 114358605185036) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999369) (lf 94560953106462) (lf 1062963868517204048) (lf 57728185999369)) (node (lf 128107132035269) (lf 1135043457619820596) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 107762542116932) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 9076689875064563744782) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543626759) (lf 98966985793588) (lf 7305658333195195957270) (lf 1543626759)) (node (lf 31339772698647) (lf 1144037459110920222) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 9298167936022699835476) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 8559955857719852957704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739465) (lf 1008900885470511148) (lf 9002902910864219226148) (lf 1006739465)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 16845471756) (lf 2056415) (lf 2056415)) (node (lf 136905574121656) (lf 6789068428839538032652) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10551960982613777367054) (lf 1008916274136809539) (lf 9002947957855609290808) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 7379562416274619760686) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 81373390077966) (lf 3490077) (lf 3490077))) (node (node (lf 11068532865973856059428) (lf 918828887084204062) (lf 15972810840) (lf 11068532865973856059428)) (node (lf 1679437) (lf 1117009268034928694) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1130534361642156102) (lf 15638241481) (lf 15638241481)) (node (lf 3375445) (lf 6789077440436839301140) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 8560036929110215540756) (lf 548883)) (node (lf 11745452175) (lf 918833285130780702) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 9371864829330008408128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 1269848) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9740205152082650513412) (lf 112155286855710) (lf 107762206408726) (lf 9740205152082650513412)) (node (lf 9076653869361651925158) (lf 1135006070465789992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587159) (lf 1130494775062216712) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513108) (lf 8560036922513145774088) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408787) (lf 918833290969448500) (lf 7674728331454972461094) (lf 14295408787)) (node (lf 4362592287) (lf 7379562415175108132908) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 1098963530759962638) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 6789149493632830849036) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026919682631049378) (lf 963886874261880867) (lf 9002947964452679057476) (lf 1026919682631049378)) (node (lf 1646665) (lf 8265096203806836424750) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 91269867700262) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 90169483231246) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 8707745989688981749780) (lf 7158066364012550996100)) (node (lf 7717969971) (lf 963875879145439262) (lf 7717969971) (lf 7717969971)) (node (lf 12322920488879004368910) (lf 8265060189303468556360) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8523735143) (lf 1130538762373087342) (lf 8523735143) (lf 8523735143))) (node (node (lf 3020005387) (lf 107213926793256) (lf 8707908120375079010326) (lf 3020005387)) (node (lf 136902151184567) (lf 1144019866924613672) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 1130537656016338952) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672231) (lf 108860778528776) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14429642899) (lf 136351656992822) (lf 936839987864404006) (lf 14429642899)) (node (lf 1441187619047702584) (lf 8265060173910305767468) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 1044920335634071572) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 8707745985290935238668) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 1144031964036055126) (lf 1044943972181147718) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 9298023803242437673012) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 138001058037816) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 8707691943194918322190) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 9003074038853966594068) (lf 10000375941)) (node (lf 101716973625493) (lf 1144026463994478622) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 8265096220299510841420) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906709713) (lf 5534662808028219293704) (lf 15906709713) (lf 15906709713))) (node (node (lf 2080497671) (lf 16644333608) (lf 8560118002699601379364) (lf 2080497671)) (node (lf 2056381) (lf 1008923970718318632) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 936833944040112140) (lf 761931) (lf 761931)) (node (lf 9150697582724241866934) (lf 6051171644292049518604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269907) (lf 136352327295040) (lf 8707746009480191049784) (lf 1269907)) (node (lf 1728707) (lf 1135043457082949676) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 1130512368188047382) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 9395961868) (lf 3195157) (lf 3195157))) (node (node (lf 90068884478223274941366282) (lf 105557411561502) (lf 13959364688) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 7822284278442500816950) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273269289) (lf 1130533261996294212) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260743) (lf 9076734911060837531662) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764917767) (lf 4496621598) (lf 8707610882799672016918) (lf 4764917767)) (node (lf 65424633159703) (lf 810742494416699432) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1117015867252277334) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 7674521149379438624776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 149534520999944) (lf 136352529481772) (lf 1044925280483475492) (lf 149534520999944)) (node (lf 8389140541) (lf 7084360466799689891884) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 738668412469018638) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 8707529812508821061644) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 1135017065582231619) (lf 1098979471933505592) (lf 303139)) (node (lf 8412670172896167502018) (lf 1116998272381616174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 891802896575283236) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 7305586271203111387150) (lf 3440927) (lf 3440927))) (node (node (lf 11611234469) (lf 136350984929310) (lf 135255768875116) (lf 11611234469)) (node (lf 59928820162573) (lf 1117015865104793654) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 16845946950) (lf 7315742763) (lf 7315742763)) (node (lf 3359063) (lf 675621313871790100) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 7305739396888977145876) (lf 1204357)) (node (lf 12819226767) (lf 1135006070465789982) (lf 12819226767) (lf 12819226767)) (node (lf 8707854107422429315212) (lf 9371900858127027437632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 1071984265065775208) (lf 16980484301) (lf 16980484301))) (node (node (lf 1138699) (lf 117653515821086) (lf 8707754997987748134934) (lf 1138699)) (node (lf 9076653868811560468630) (lf 954863182198259752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003799) (lf 1130511267736879112) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298262528114529304756) (lf 8560117987306438590472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 8781532975879558823974) (lf 1237015)) (node (lf 8523341879) (lf 8265006130714777223212) (lf 8523341879) (lf 8523341879)) (node (lf 1135030266232471756) (lf 698140415546802196) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1148555359906676926) (lf 9076545758776975998988) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1368103) (lf 1008922877850550356) (lf 1098986069003272260) (lf 1368103)) (node (lf 40136939708425) (lf 9298122879135705120814) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1130533259983028262) (lf 15906676933) (lf 15906676933)) (node (lf 3457325) (lf 7674593210272011567118) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 9002902902068126203924) (lf 2483101701)) (node (lf 12282388627) (lf 918844280247222302) (lf 12282388627) (lf 12282388627)) (node (lf 663629) (lf 8265096218100487585864) (lf 663629) (lf 663629)) (node (lf 16040943791) (lf 5239505895649074839560) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167751181) (lf 105564055535656) (lf 6789149506826970382372) (lf 5167751181)) (node (lf 16711688377) (lf 1008916274136809512) (lf 16711688377) (lf 16711688377)) (node (lf 1108003719927611542) (lf 16845438984) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775440055) (lf 114358336749576) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870385950048390) (lf 900825483422752832) (lf 9002947947960004640806) (lf 963870385950048390)) (node (lf 175926223011896) (lf 7896161321232462676012) (lf 175926223011896) (lf 175926223011896)) (node (lf 53332690018385) (lf 1098963531162615828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3514795) (lf 891789697939456012) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 1135030259721961539) (lf 13288276038) (lf 22542605918217)) (node (lf 57730333745161) (lf 9298059832039456702516) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1071957876786708536) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 8560172033800502018062) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 7231862349700968775702) (lf 13221666949)) (node (lf 6936804533563976614036) (lf 1135023662652096542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 1117015866581188684) (lf 16309199059) (lf 16309199059)) (node (lf 130857723298000) (lf 7231763262812585050120) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 2080497675) (lf 810742501865848876) (lf 882795692824231972) (lf 2080497675)) (node (lf 2056383) (lf 1144037459110920232) (lf 2056383) (lf 2056383)) (node (lf 12765696389844770111562) (lf 1044920335097200652) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775554745) (lf 7305550241306580729868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 156136825651220) (lf 1144019866924638272) (lf 107764488110136) (lf 156136825651220)) (node (lf 46734412128261) (lf 7379508373079091216430) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 1130531059885998102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211543) (lf 5534689832924518449166) (lf 3211543) (lf 3211543))) (node (node (lf 11745452171) (lf 16643325982) (lf 127557308317776) (lf 11745452171)) (node (lf 1044949476249731208) (lf 9371810780636921724982) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282128667113555558440) (lf 1130538759554515012) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375437) (lf 1071934784022446094) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 95662008287262) (lf 7231952421693516349462) (lf 11208302727)) (node (lf 135802102669491) (lf 1008900880973791272) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 1135043460572610656) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320629) (lf 82472499068936) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 149538950184968) (lf 819750794189783086) (lf 9003056033251550101540) (lf 149538950184968)) (node (lf 499757) (lf 7896017206044386557996) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 828747553117241358) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 7305586270103599759372) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 963882476215304227) (lf 127555697705016) (lf 1351843)) (node (lf 8412670172895966150788) (lf 7822320302841473335342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 1071946881670430756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 8781325797102559870990) (lf 3178789) (lf 3178789))) (node (node (lf 15906218149) (lf 819750793317302302) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 7527172407557188288576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1130533262801600592) (lf 16040943819) (lf 16040943819)) (node (lf 3277145) (lf 6125057704176870785044) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 8707691946493453205524) (lf 1204359)) (node (lf 12953444525) (lf 954863182198259742) (lf 12953444525) (lf 12953444525)) (node (lf 5436399631) (lf 1117015865775882304) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590573) (lf 1108013062084804712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9814001136676590682123) (lf 16643285022) (lf 8560226081394077073430) (lf 9814001136676590682123)) (node (lf 35737953558569) (lf 1135007169977434152) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151126) (lf 85221278679048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260727) (lf 882780299661443080) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47830836371463) (lf 1135006073083625524) (lf 7674737338654227218470) (lf 47830836371463)) (node (lf 12953575607) (lf 7527172396562072010796) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 1130494775867523092) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 8560117989505461846028) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 1135023665269669972) (lf 9003074065242245660740) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 9371954891426951331886) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 1130538757541249062) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 8781397854696597929998) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 9002947938064399990804) (lf 4630618117)) (node (lf 29140480991253) (lf 136352864206878) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 9298122893429356281928) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 6789032397843495747592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 94567463469188) (lf 112163272884264) (lf 747687704002871332) (lf 94567463469188)) (node (lf 1007677) (lf 954875276826345512) (lf 1007677) (lf 1007677)) (node (lf 48934106603593) (lf 1130484879725854732) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805995245751) (lf 9003056017858387312648) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237129) (lf 954868679756505152) (lf 1071947978161979430) (lf 1237129)) (node (lf 1597507) (lf 9371900847131911159852) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 16845537300) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260681) (lf 936825694213242892) (lf 3260681) (lf 3260681))) (node (node (lf 57727112241161) (lf 138555109433468) (lf 127556637229126) (lf 57727112241161)) (node (lf 110514274869385) (lf 1117009267900710964) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 12349300792) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 891790797451083790) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 9002749780780306956310) (lf 1006706695)) (node (lf 9002857884217955877012) (lf 1135024762163740702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 1144050658485190732) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 78074452492296) (lf 16577896691) (lf 16577896691))) (node (node (lf 95667109314694) (lf 918828892922937388) (lf 891802892078989348) (lf 95667109314694)) (node (lf 1400987) (lf 6715398563727063498796) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 78074720927756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1288063580368977934) (lf 954873077803057187) (lf 9076689898154307928120) (lf 1288063580368977934)) (node (lf 97926681115941660810297348) (lf 7527091332868290822190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1130537656955863062) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7305577264003856629774) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 810742494416699422) (lf 1099005860212703320) (lf 1417261)) (node (lf 15772262603) (lf 7822338321638029361206) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 138001997561926) (lf 16712016103) (lf 16712016103)) (node (lf 3359055) (lf 127552879132686) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 100066497314846) (lf 9002839852772854530070) (lf 13355835527)) (node (lf 135802102669479) (lf 1008901980485435432) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 698136016694919176) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 738665111585325064) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 954858789453594670) (lf 7305739406784581795878) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 9371756731943835041836) (lf 16980123837) (lf 16980123837)) (node (lf 794717) (lf 891797947900542990) (lf 794717) (lf 794717)) (node (lf 139104664527037) (lf 8781325796003048243212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 7674737355146901635140) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9298059828740921819182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 828753599156125734) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 6125057700878335901710) (lf 3326245) (lf 3326245))) (node (node (lf 8707709974640019669132) (lf 954858784151683102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1117002671636152384) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 13959913552) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391835) (lf 738671708655091732) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 7305658332095684329492) (lf 155655)) (node (lf 11142328850567594852366) (lf 1144009971319816222) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 8265060184905422045248) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 138004682096728) (lf 15906726093) (lf 15906726093))) (node (node (lf 2751537159) (lf 109955995164702) (lf 8707745990788493377558) (lf 2751537159)) (node (lf 135802505322663) (lf 954862082686615592) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1130485978969063432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 7305658325498614562824) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704687637) (lf 819754099167117364) (lf 9002839861568947552294) (lf 5704687637)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 1024093) (lf 1044920335231418382) (lf 1024093) (lf 1024093)) (node (lf 69826975227967) (lf 8707601870102859120652) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 88255274414894044026257412) (lf 1144026466477916236) (lf 108864805060676) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 9298077843139431333934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 1130512369261789222) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 8560027918612425900046) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3195245) (lf 7674728321559367811092) (lf 1597579)) (node (lf 1466419) (lf 900825483422728222) (lf 1466419) (lf 1466419)) (node (lf 12322848423588385046542) (lf 9372081002112122585152) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 8523735147) (lf 15838961772) (lf 8523735147) (lf 8523735147))) (node (node (lf 7453250302387237781643) (lf 139648916504606) (lf 1071939182068957206) (lf 7453250302387237781643)) (node (lf 12416639157) (lf 1008911876090232872) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1071941932593037320) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672243) (lf 8560181037701221892104) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10256777044238822162438) (lf 900819991971561526) (lf 9002902911963730853926) (lf 10256777044238822162438)) (node (lf 1144019871287656622) (lf 9371846803936382615596) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1040479) (lf 1130512368053829652) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 7674728317161321299980) (lf 3293443) (lf 3293443))) (node (node (lf 127005875298439) (lf 136353804476502) (lf 9002947965552190685254) (lf 127005875298439)) (node (lf 44535120437257) (lf 7527136372163099492404) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1130512370469748792) (lf 7047274567) (lf 7047274567)) (node (lf 3211577) (lf 7674674275065304383502) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 8707908119275567382548) (lf 10000343173)) (node (lf 64324987297813) (lf 1008918473160097822) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 1135043458961997896) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 8559919828922833928200) (lf 16040927441) (lf 16040927441))) (node (node (lf 1171471) (lf 123156241842216) (lf 7231952429390097743908) (lf 1171471)) (node (lf 1548467) (lf 1008922871206674472) (lf 1548467) (lf 1548467)) (node (lf 1549291054346977352) (lf 1130511268005314572) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9372063017957968363734) (lf 134149546344456) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12416360585) (lf 1008911876090257472) (lf 7674728341350577111096) (lf 12416360585)) (node (lf 1614019) (lf 1117015864433705004) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 1130504671606538262) (lf 123709958095056) (lf 123709958095056)) (node (lf 3408145) (lf 1044912086343942156) (lf 3408145) (lf 3408145))) (node (node (lf 10920940896786378440712) (lf 95660598951966) (lf 1071971067906162768) (lf 10920940896786378440712)) (node (lf 114912455598217) (lf 1144050656874577972) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 138001863344196) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 108861181181966) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 116559171977283) (lf 7674593214670058078230) (lf 2617368583)) (node (lf 65424767508519) (lf 138555109113886) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 1135043459767304276) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 6124994647185017716744) (lf 2007157) (lf 2007157))) (node (node (lf 5435940877) (lf 1008900880973979692) (lf 9076689887159191650340) (lf 5435940877)) (node (lf 4362575925) (lf 1116988376642601004) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 698139315632504846) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 7231790286609372577804) (lf 1024123) (lf 1024123))) (node (node (lf 1843393) (lf 1008916280780783688) (lf 114361557975096) (lf 1843393)) (node (lf 125908377215173) (lf 7527136368864564609070) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 828752501791981604) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 6051207674188580175886) (lf 3522845) (lf 3522845))) (node (node (lf 11068532857727317475340) (lf 954857684640038942) (lf 1108019656671527000) (lf 11068532857727317475340)) (node (lf 59928820162635) (lf 9298113876334496874550) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712016073) (lf 1130537660177088582) (lf 16712016073) (lf 16712016073)) (node (lf 3391829) (lf 7231799298206673846292) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8707610881700160389140) (lf 77978150488493595035746308)) (node (lf 12819226791) (lf 954862082686615582) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 7896161332227578953792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 1007704) (lf 16980484325) (lf 16980484325))) (node (node (lf 13490004103) (lf 112163272884254) (lf 7674737329858134196246) (lf 13490004103)) (node (lf 9076653869361651925142) (lf 864791188308672552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513076) (lf 9002758780282980319240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925125) (lf 954862087988478004) (lf 882796792335859750) (lf 12147925125)) (node (lf 8523358271) (lf 7527136367765052981292) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 1130537656418992142) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443678942) (lf 7231871351402665394188) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026915284114751620) (lf 963886881576763476) (lf 114362363281476) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 9371900848231422787630) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 137999850078246) (lf 15638241477) (lf 15638241477)) (node (lf 3309867) (lf 6789149494732342476814) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3285391) (lf 8781532965983954173972) (lf 1089541)) (node (lf 12282405043) (lf 136352327270430) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1117004871196311624) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 16846274670) (lf 8523735087) (lf 8523735087))) (node (node (lf 106501) (lf 107214061027368) (lf 9003056025554968707094) (lf 106501)) (node (lf 16711622839) (lf 918844280247222312) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951430) (lf 1107970729612066824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672215) (lf 936823495189987336) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 8560226090190170095654) (lf 14429642887)) (node (lf 1441187619047702584) (lf 1117004869317263404) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 1130531059751780372) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 8781532961585907662860) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981061849222) (lf 136354475016259) (lf 1071965570348023878) (lf 1035927981061849222)) (node (lf 57730333810761) (lf 7527172400960118521908) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 1044936279022436408) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 101164599672846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 134150351650836) (lf 11074117765)) (node (lf 134702591025317) (lf 963886874261880862) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1117009269511323724) (lf 1728595) (lf 1728595)) (node (lf 1941737) (lf 6051171642093026263048) (lf 1941737) (lf 1941737))) (node (node (lf 3154370575) (lf 138549404860456) (lf 9002839860469435924516) (lf 3154370575)) (node (lf 1564851) (lf 136353803845672) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 1130517865075179532) (lf 1007709) (lf 1007709)) (node (lf 9372063017957162926262) (lf 6124958620587021942796) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269899) (lf 1135012670153392192) (lf 8781532985775163473976) (lf 1269899)) (node (lf 1613893) (lf 1144050656337707052) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 85222218203158) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 9076842996352382992396) (lf 3277077) (lf 3277077))) (node (node (lf 11745468587) (lf 109955994943518) (lf 8781695128555888640080) (lf 11745468587)) (node (lf 936859236700815496) (lf 8265006136212335362102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731139051561) (lf 1130534361507938372) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293511) (lf 114358739402766) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 94562496643102) (lf 8781397859094644441110) (lf 4765048839)) (node (lf 93694038668630720082395158) (lf 864785690750451752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 9298167937122211463254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724904574675183108148) (lf 675614716802023432) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023080049508360) (lf 1135001675037114412) (lf 1107975676206186532) (lf 1225023080049508360)) (node (lf 4094074925) (lf 7379508371979579588652) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 747682759824424974) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 8781316788803793485836) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 1135017070347386952) (lf 1107986671322464312) (lf 319523)) (node (lf 7822338331541218279556) (lf 9298023799943902789678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1130512369127571492) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 7674521152677973508110) (lf 3473695) (lf 3473695))) (node (node (lf 11611234445) (lf 1135001672419213342) (lf 11611234445) (lf 11611234445)) (node (lf 59928551661581) (lf 9298167919530025418806) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 138002668650576) (lf 16040960235) (lf 16040960235)) (node (lf 3424599) (lf 8559964871516177481748) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 7674674278363839266836) (lf 1335429)) (node (lf 16040583343) (lf 1144013269854748702) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 8265105220901695832128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484269) (lf 1130534363923857512) (lf 16980484269) (lf 16980484269))) (node (node (lf 1006739467) (lf 117653516083230) (lf 9002902903167637831702) (lf 1006739467)) (node (lf 1515577) (lf 963870381587218472) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040562678857908) (lf 101164197019656) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30238650327059) (lf 1008905279020490804) (lf 9002893904764476096550) (lf 30238650327059)) (node (lf 4228243487) (lf 1116998272247398444) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 1130485979774369812) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 7231952416195958210572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724216359) (lf 136353670258772) (lf 13154058308) (lf 30239724216359)) (node (lf 48933703852103) (lf 9371909855430677545006) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 1130534359494672422) (lf 15906676901) (lf 15906676901)) (node (lf 3506477) (lf 747675609374965774) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 108861583835156) (lf 4630585349)) (node (lf 16308953267) (lf 954873077803057182) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 1117009269242888264) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 5534653800828964536328) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167751181) (lf 109962102112296) (lf 7231871364596804927524) (lf 5167751181)) (node (lf 1116998273120780468) (lf 136352864206888) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568553853078) (lf 698136016963354636) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775308983) (lf 1044909887320686600) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1237141) (lf 918839888039215168) (lf 9076734924254977064998) (lf 1237141)) (node (lf 1581247) (lf 8265096202707324796972) (lf 1581247) (lf 1581247)) (node (lf 53332555800657) (lf 1130537656821645332) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 1135030264486920288) (lf 8781695123058330501190) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 8265060178308352278580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1130534360702631992) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 8781532962685419290638) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 7305649325995941199894) (lf 13221798021)) (node (lf 9002857885867424759972) (lf 1144030862041055262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 9298167931624653324364) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 7674485120582419595272) (lf 1990771) (lf 1990771))) (node (node (lf 3154370575) (lf 819749701120606252) (lf 8560172045895129923620) (lf 3154370575)) (node (lf 1466539) (lf 138555109113896) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1130531059214909452) (lf 1827037) (lf 1827037)) (node (lf 136905775456441) (lf 7674485122781442850828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 156136825651212) (lf 918844280247222307) (lf 891813887195267128) (lf 156136825651212)) (node (lf 97926681115943860034904130) (lf 8264952088618760306734) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 1130533258909286422) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 6051198666989325418510) (lf 3277079) (lf 3277079))) (node (node (lf 15772016811) (lf 138546786926622) (lf 134154378182736) (lf 15772016811)) (node (lf 630859) (lf 7896107283534492270646) (lf 630859) (lf 630859)) (node (lf 13282128667113555558440) (lf 13154607172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391821) (lf 1107963581578280974) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 107214061027358) (lf 7305739397988488773654) (lf 13355786375)) (node (lf 105015777091735) (lf 136350984929320) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 9372081019704308629600) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 6125057697579801018376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 9076843009546522525732) (lf 1543675923)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130504671069667342) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675216444) (lf 7674521151578461880332) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 963882483530252364) (lf 129754720993336) (lf 1368227)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1107975678689460260) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 9002686725987477143566) (lf 3195173) (lf 3195173))) (node (node (lf 12684992653) (lf 864786790262095902) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114897932) (lf 7822320312737077985344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1130534362313244752) (lf 15772246187) (lf 15772246187)) (node (lf 3293529) (lf 6789140490831622602772) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 8781478922788425629716) (lf 1335431)) (node (lf 1433773) (lf 1008906378532012062) (lf 1433773) (lf 1433773)) (node (lf 7449747471) (lf 9298167925027583557696) (lf 7449747471) (lf 7449747471)) (node (lf 130307497500845) (lf 1130538761970434152) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 16644333598) (lf 9076734915458884042774) (lf 9597722763)) (node (lf 35737953542185) (lf 1144014369366392872) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038389123694614) (lf 137997836812296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975162455) (lf 8560172030501967134728) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832447049751) (lf 1144013272338382900) (lf 891803991590617126) (lf 47832447049751)) (node (lf 17114341567) (lf 7896107278036934131756) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 828747553519894548) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 8707691942095406694412) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 1144030864524427348) (lf 134153572876356) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 9372080992216517935150) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 16845684774) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506479) (lf 9076545759876487626766) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 1044916484390453268) (lf 2483200005)) (node (lf 64324987412501) (lf 1135017065582231582) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 9371909869724328706120) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 7231754255613330292744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112159649513604) (lf 116559171977256) (lf 8560036937906308562980) (lf 112159649513604)) (node (lf 516139) (lf 1008918473160097832) (lf 516139) (lf 516139)) (node (lf 53332287348809) (lf 738675560435449868) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323415) (lf 9076842994153359736840) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1515671) (lf 963875884313002048) (lf 11140792358) (lf 1515671)) (node (lf 565315) (lf 8265105209906579554348) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 738675561106538518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 8560226075896518934540) (lf 3293449) (lf 3293449))) (node (node (lf 31338833158153) (lf 138555109695612) (lf 9076897071433748742214) (lf 31338833158153)) (node (lf 128107132035271) (lf 8265105214304626065460) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 16845832248) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 8560181040999756775438) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 10939293726) (lf 9076536757075279380502) (lf 1543577607)) (node (lf 9002857885867424645268) (lf 1144031961552699422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 7231790284410349322248) (lf 16443662515) (lf 16443662515))) (node (node (lf 11678113930) (lf 954857689941966892) (lf 8560181053094384680996) (lf 11678113930)) (node (lf 2056363) (lf 7527055302971760164908) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1107970729880502284) (lf 1810587) (lf 1810587)) (node (lf 136905708437688) (lf 5534689831825006821388) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1288081172555022350) (lf 954873085252239432) (lf 108863999754296) (lf 1288081172555022350)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1107970730551590934) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 666610816082149390) (lf 3391773) (lf 3391773))) (node (node (lf 59926403964941) (lf 819749693805658142) (lf 1108013059601662040) (lf 59926403964941)) (node (lf 13758980235) (lf 8265060179407863906358) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 1044943975603830854) (lf 15638257865) (lf 15638257865)) (node (lf 3408207) (lf 134149948997646) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 100060054863902) (lf 9076626829067826954262) (lf 11208417415)) (node (lf 135802102669463) (lf 819754091852234792) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 1130481580922486792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028021) (lf 8560027915313891016712) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 1008901980485607470) (lf 7674674288259443916838) (lf 1220629)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 891790799799894030) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 6125057699778824273932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 29140078370853) (lf 136353132675139) (lf 891820484265033796) (lf 29140078370853)) (node (lf 127008023060679) (lf 9371846805035894243374) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 1130504672680280102) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 6789140487533087719438) (lf 3162407) (lf 3162407))) (node (node (lf 1433647) (lf 963865983540641822) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 9298059838636526469184) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429613) (lf 16846028880) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473755) (lf 8560027921910960783380) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p30336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10041ba4f9d81f60984075806100ba016c7ce926d2532037c7ca529984c249b406f8f9119e633bc948c3b9069248941c285570ac212a425183ff09e60fe41f1801306e10ffe2a283ff08993e7694881ff01f603ac043808900c2017409b813f1f3a44347ca900921fe44b410c91331b1636241a4826100b6036c0528013004604d424584a9095a128c89b84f3223244d48988631252f44bc923c3bb24cd44d62ca840706e9446622f847924a2091489a4f9d83fe021c044806100ba44647c883b9010e0224030805d00b64a2c9128f990b8217147ce8f9f0c6219447cd511983fe0d24130805b0432036c052928b248e004c0118135095212b42519119077248942ab837108020ffc2798d971b2636743188d94a233445488891190c621944889529184c24a0602d9280a4a3001c00092508e9b21043a6482d8e5220d2409c5d7030a1ddc40e471b8772489234ec59d00ae0dc2318c5ab001600242bc85eb0bae206c38d8813105a155434e8630a49b20143e240fb81f60984075805f00c2018c02d924d2522423c9369066a52303ac030806300b604dc948929522394a46075808900c2017402d926d1f2a44b480480d9004604d42458a70a49b03ec130805f00c2018c02d924d2522419494ac17703514a4613080fb249a017c030805d00b649b406f8f68a49b04dc94880df24994946084925109894a4e3f9877790821dda926c08701120184031805d00b63e4c7de8f5d02ee06c423485c30b7a3f0c9268fbea523016c9368349010e0224030805d00b6002c000928b01be3e5c7ac8f9908d215f4926835d1f3a1efc2e0871f07161fcc947c48b09894a3632e86cca5170efc933c5bb24491df62d1857d0012000493385d7016a208c0c1872d8e5a1df2944c0870112018c02e805b02ee084c1088fc31eba3ef4234924d1f7e16f40d740a7829e029a92bcf9d041f11a4926420b841e082c171524d801600042be85a324ad03ee13080fb01d6021c044805f00c2018c02e8f6f026e49349448fbb04224472944c05b0016000491285a10b9216ec804912d225e11a493bc57d24af175c924835ca49b0d3c075808900c2021402d83d5079e16ec1a4838b091649dc804912d14e311a40599256843b1314929835c81f7087413080870112017c030806300ba016c07d924d14e2489432885c920da0fbc557524d9eda08448324a71869e017c030808500b649dc83940fb843a021c044813f251215142a18a71069e0984030806300ba021402d80fb249a49dc7c9524d80c2018c108912a81f70d3c130806100ba021402d8349077e4a2c926813524ee0e2c011814d01f633cc2b083e309e5493602d806104c24a2c043808900ba12b49468f991f3e02cc926528d869e0984042805b24ed4a2e923821101b6029401181350946367c2795289869e0984043806100ba021402d844d043e194c93b83d11f42098406d8023026a12b43718ac1016a29da943c81f250b20bc3fa40a5814a036a941c245177949ee1a483849edf3dbc108906694e3087c0588a70a44b0d241c3421d843a098407580a924f6142c1a7808701120184031805d00b6489420783df01b63eec7ca928182ee496a912c4451542273c1759224a4f708740b4527782ee49da93ac34924f5087604380eb24ea02c402e805f02ce087293bc1af0b7a17241e849c58a0e13f45a44769a4ee1da210ec21d138a29d40ae84fd0a3e1ce293fc42710b31ccc3b747398e721da23f0c8590fc149362d2924ca4eb021c93a83130612273293ec2111ed549ee2e48386a4f3171c0d7527586260c444e380b124e949de4298806a4eb0c4c4e252738a1e1202938c3490715271610e89c4a4df0d242e4838aa4db05dc2e481b0a4d71efc42087a6a4d3142c222840ea4cf168c92647dd90a61f72932c7c30e9f20bc3a74829906e20a2931c65d0d194946928874ca4c31434180925f8dd61c1292ec8410f7d496e2e481ae8fdb214c3f647efa4622022399c7330fc11e4e42387928e731ce4403853c8e631cc43f752598a26105292bc00b00020d6492ac4c524a71efc928c8410fe51e863d0883d0ec1493e404875f8e5e1d7c0aa47118dda1c42926c00b000215f41ad924b8bae49263df88411039491e0a780da90931e8441e8848a48b155c36452438e6a2132920c5bf0d9148fe14a923d85ae086a91dc17902f60b8a91cc3df09e5487e373921ea46f01c4049801301b548d6399874901e148ce3d99231908e1d7a917d22106591e2e38d878b039948b617682e9164948ae1a5834d09e502ee05d818903f948a607f86670905073e11781cea44f0344912c5292419073e0e782ff05c5488e2838154a443483c3d94b5b86160c245ad521f8a0e1bda90ec59906e5486e41f877e81bf037c00d80e0a4331ec4196521790ba1ee619687378e6e1ee290ac71b1026155242cc83110b1484e10388590f3b20c43ce479990a61e62908c4530905483e4238844a41b0c34198920b82c648263d8920790a61da2902c1632407216c3b8c80f0ee121464298850a403206c41f8812a3ff0cc48fec85110a61ec28fdc30b0ecb0bac19880b10f6e055c39ac7350ec947e6058815723ef03c48fac75f108e1d1a8f9c0b101662cba19ac51b0a790cce19a82b9066547c627e82eb02a9150628f830d02c114fe2a084cb0a7d47be2fc82dd09e5) (ReplayFast.packedGroup 6 0x496e041925a95db49f45d682f715d949f617682e705d22bea93bc4dd09ae0c8c389526b8d62083a92bc175009e062a34bc0d101a6271a348c6970ab61a42900c2cd058a1c52425c6e70a0602d4409860103d2212c3cac8310f2944f62d385d6a26716740c9513188ee13ca896c09f017944a632e868e84f319742cc868e84eb09e413a82e2a24b0c8414551238ae200b288ec7af10451b3e04f80c08d971b2c2b186ce836305dc2e381b090af0d1c284850b06e920f613888570f4720f43d151198d921b1c14484b0a21b09fc258510b88aa1992882c09f01b543060bc81d1005942ee133819ea0e7007c2ba5071868201bc1be506d8ef220ce4178832a0d705dc2e18574a0234044753806f1d194046030806322413fd690d873a9f870b2c2794fc1a436206a3e4c7c9107e1cea3f4c83d0fd13e962ba86ef0cc213ca422c30b06591cbe422872f101214ea1adc33f06b53e4e41f87c89523099c548418382da060a37ac6e70de93dde19f857d074a0d6a7bac2410afe00fc0c24f6f8afa0ea42eb4f6b85461dfe3bf883f0f49031634587028187030c00980c49eab143c1b0840e9b131bb429886c30e25361618b8cfd81ae058a677c30b1f2529c634386770ae9204e17b86010df11ea629e83310efb203440787b68e0b1bb418f852f0e2616fc17e850d0e0a17bc38b43f78a5e1d421f9c3f3099a0fda3a8c6ed063e1c5224ec49d0e531cc43b6471f8a7611ac0aa471d8a261c1238bc6eb0e061c1432e85930ae9195e0ba80490b36093c0c844a980aa0dba23cc00f0e3e1c721c2c081070911d637686a70e26138433243bf8a7a1c2c1c5c851100d0876005800104390e161a484ad0b8a0e2a142c58f06d9021e0bb827b035d0026004805f010e018c84c4281855e1b8a107c3230e21021e00480eb00be018402e805b010e419c7b7820c81131ca43a8408780c2021c004805f20e5021e004808700b6017402f8089041b1724052c1770359022610882131ee9021e02d81770b9206b41088009010e022402f805d250208347b8827d028a0abc7bc8f55156e16ac1df83b91ee63dac23480a4841b084400485c902ee021c044805f00ba021402d928b244a3dcc1dc85a31ee2052c7b580a50efa119c7b38f7700a6166c129819081f7094c089400981d60184031805d00b6002407d8fbb041a447207dc00900c2018c07d912a841711d423c84f2835314cc0b440fb8012018c02e805b02ee0e1407d8fc30426170c0d640fb8012018c02e838502ee016c07d82151f7e06b40d4855704f60a141408fa500c601746808cfd010e022409b8f5d1f7a083c25488131f620b8c7c1929b03da063a07dc063001201741c28d0119fa05dc07d827b05023e94105806300ba04dc7ae8fbd0952194c7df44a9810e0224031805d041e204c7d88f83253616746c240fb80120e1407d8177010e0224031805d00b604dc09f92891f622a4454d81af078a171c371438580b6083210ac1770b7a06b2106c21101c10296005800124ed00263d480eb010e0224030805d070a3e5409f81372012002487f834900b6037c1c580db042a08642ab85670b8a16ec0098023226644bc09a8813051a42ec1178190801344b409f90ff026e40242458a71221a128c254848b1b1636241a4805b01be036c052820d0432004c01284f32266446489a91310bf24a5c1a48813001242ec32b859d0aea0dfc1b943858f52017403083851f2e04dc7ac871719dd3e7634286e099df01740308cef19e60d24043808900b64a2c948838b1f323e442e092568e2f1ea402e8061070a3e5c09b8f5919de33cc044805b091629c49488f90870b016c06d80250046004c06f8219042a4a2c09f81370f520d2407d8087011201847ce838b070a04d42ab85c507720a3411781910e2e43ec88191050efa42d238bcff51f82444489d900d0e2e42fa7fad115227a404438b90c09f833fd47e0910f0efa42f27fad0050efa3fd27e0c813041e42da7cec05b251604fc25681310dc62a6a7c9c2ed066136160f8818e8feb1ddc3d340098b46002c00485eb0af2155490085d88e4b1c943fa84c48f53016c94085c9069204c41c5471b82ee06ba38bc58900160004234824106ba49ac15146318dda1c5a1ffc82f0f5103ee13080eb00be0184031805d00b603ec1ff86311eda3614832463184c2017c030805d00b618c48338f6f24d918c6130805f00c2017402d871b20c63da41dc92250b82171483790710ca241b4070806100be016c945906b010e02240ff86308e37017c02e805b0b9249b438d927c87ff0984075806100c6017402d8f9d07fe3eec88e8d8584224a521ffcf9d00c2018c02e8fc11f26037c03080631f3a3f0407d83ff221512ae1a3817500ae00b21ffc06100c601747c98219224a07fc13080870112016c06d8023026a0ffc25591290ca2448c318865322410ffe130805b00c2018c02e8f9301b6008c09a8013014a086489281ff068e361c6c2808701120ffc89092a1094a114c89486312532448a950c4f30a8a4a7e110816887ff0d1c1e2858f07fe0dcc94ec45309e53f06130805b02ee06a47ce821103fe017403182131f823f0a94dc0870112018c02e805700aa3e0c4098f5c9f8305dc13080870112018c02e805b035e171c2de8fc51f7e18c43288fc09027090400480010b4615fc40952998b2a)) (q (ReplayFast.packedGroup 6 0x16dc9758643082613a42fa85750ce6050c2415343a1d6438e20e841f21c54d060258092a67f43ac99f807710a50f7e1ef80a69adf35b46b784f2a47f0c8491f533fa1d649ec429533da4924c5a994c3af0746435a96cd3170afa010440e925d06b9438696c90e0a62f15f42ea53079f0a0ebc7c352f7a57a4b12958c3eb1eed4a9e372865d0dc54a8e2ca8370a53309843685297883a106c7c4485390a643741cc90eca4f3138424151f98426170c05251efa3de43741c790d4a3df0e8c1cb90d2a2331d3c0074853875e0e5c86f484b8b920e22423c5bb07111c7e27e871e907f171c88c40e180f2038241cc06d254d20de2d492989063018494b482f87424a8a411c2f523f120662d49278902f018498348158376208a409c2f71095203e37891ee88070d1c201480d873a4c5a402c3472561200e03792f690031b9c40940c58dd60312382c70507ed1bee37386fa830f05b40c3418182da06020c2c16d03090d5e19f835686b30cfc1ac435f867e0d7a0d0c16f03410df61a0837c833b05bc0ce470d8dd21c32384c6e90e111bde37386f68df31b9c37c470b8dd21c2a3ddc3a926511dce3dd87728ecf1eec3b3478d901e1e323d7c80f10191cae3d7872a8e831ebc3a04727900a1c9a3fbc8050fed1f3e40287ce8eb320143ac47d990621f623e9c8310fa51e2641887888e9320c43a44743908e1d0a161c84705851f5e42387d68f1f214c3c7409d90a602723ffc82f10711c8e41b87228e3320fc38c4555903215523fec8170aa91fee40a855489ab200c26a47ad8ffe13523c7c7fb09a91e3640084d48e871ff426a42c38f5a0b0a0e6c78f03991c8e3c681cc813b1d0c04e400f8e46003a390c721001d1c6638c800e8e4f1c9c007472b8e56003a99dc5c107054b1603792c485270d24149482d873e20b212fc34904bd44ce0ba9132a2171bbc88552018a5e480238ec6eb0e394ce62948d849eeb07047ba44a9868e12a289ac34722690a161a38284810f01fc04340fd829a03f2332c6ef0cc9076e0bc81da8e1f1bb438747138dda1c4a38ac6ed0e2906ae0bb81aa87c70d2c1f1419382ea064a0c8c175032106360ba818c831f05d40c7436f868e0dba1bac34706e917e637885f88e071bac38147018dd61c0237fc6eb0dfd0e261a48388847305ec11c445d869a11720c5c1750315487e17c921e86e30d1c1b8436d868e0db2144c07f05114c2e2e2930aa58701fc96152dd80f64b726c4c3231b1149b6041926c8d3b0d1c34e5337a172434c2d4933280d301a40378f7c8807100c1b841ad805a15940d6533588a612ba999c3a92641067e2d4816f1f82067a998c5c9265f01d40bb821103594a4635b86e0a50301ac0b792df25024a42957c3a9255d4cb62e29224a65701dc912532980824aba011c02301794c9e2e09224a5b3165496c41cf8642073a992c075035d1e1e3d78786a5cb06ec972532387be104a990c0411ede4924957529b83764a6a93cc1bb0b663f067e085d6851305dc14492788eb71d6c093531f82ee09f42e381aa835f05dc0d747e7908e1f9a957c33f0afa4aba98ec03701194c4e919832aa2630d04989447b88f644c21aec33f06b94c6e0b7819ea5cb05bc2d492e4a6330c0417153178af644f292dc17724b54c56019808ca62712441be525b84f6496a988c07d24e106be2e381aea61f020c937530da49244f288ed11d0e814b5e25392d6a6170d2404084ad07114a2603592889083143c24143bf8a3a0efa413c841104d4c262c2846d0cdd4c1e0dc82671ed616ca982c02301c51eae42987ab05854c0e07b930188d2010408452ff85fe097297ec65d0d8d4bee122846d02114be61808254a5ef09949624387869216ec1e18386a5eb05dc92d44898d6e0a42242c48509b21222971c06f25c54bce3e2866e8eb71d6c3d787f8a5e31adc25a4373868e0dca977c4e909c612ba976c58d0bd14bae1e492cea5d3010423480f706ba049c3de8753907e1d4a973c04d02254b96132819ea5b30d1c02892d8a5c74b0495e85b382de16ca3dfc7bf08d221043f984c8a5c317ac30152df81ee049a96ec21104294af695e87cea5b7018404652d988160dc2204c40907fa13ca96bc4a109e54b5602680bea5a71a9c2ba482d80c64b023e2c82d0f894b462dd83bb259f163c2f452cd813e0372965c003024d42ee0b780610b6716cc85d41af84fa06ba964d2310ed54b1e01b84b6a58b05bc2da819ea58716f404352c1868216c4247837ca57f01540a552b98f9e201441085d0a5534aa43c3529b84ca09147b5929a904716a4132929b1f824ae20fbc7410f5e208c2ea41ef83ee07bc17152bd900a1e1295dc4e3081903060fc840b01814ae62bc85d6a56f16fc36885690c814ad67c9881a896f0cfc2c2846706b912d625a84e1096d49d60419274a567114c25952b18cba16642ba52af88d20d72956d2a5024d48761a3921ca55709b494d52a98f5e208c2e952a786820df409192a58eae1f32951d13d00c62084046873f900a1cfa149c5c500ee0e22148c291059e0a4a36cc58d0db217a27bac16d1ee94a8634682330d214a6e0b79290a53305bc13381bb033e3f042ec529782de06e40ce8ff501194a462d4806b033d0e0e1a48382a51305bc07b8265033e049c940c7830eaf20bc3ab425f80fa0e1a12dc25f058e096a93ed20302c1) (ReplayFast.packedGroup 6 0xe7c2da808d0f920df29d8c469008249541ae53af8b224eb6024818ea6830f0c9a053aba6f6090c3fa53a98b6a067298cc6930d1a08bc98c530580f24c1409a53a780fa4c9a877c46d21dd4e962d48f6ea74700cc1d59362a7431ec41984181848206029c8c59d27214e7e2ce8057039d4e76029859b04a606429cdc05106dd4e662ce805706e94e5e01a808ca72b15a42ac8692a727093c0c8539180ae0dca9c7d24906b51de63bc8184a71b0844966538b84063d9a9c4c1f322594e1e03c80daa70b163c1e28402a68b01549a2440380a2100a9c1c7d90f594dd62c79374a70309340c852478106491a9bdc24326f54dfe0409266a6fb16241ad537b8b0e06129bcc11104b14dde1ee85f88feb1fd415147798ef204229bac3bb06e1492e925835aa6e701041208184a6e301ac132931aa6df166c0c8530da61a20729b6c4d709654dae2ab9224a6d304449085367825a03f29afc04900ea4d7a9b2c591031d4d8e234835ca6c312441cb837ca6bf16f42c881cf8e3602940c881cf031d4d762ce8190a6b7012c1e38092a6b316740c753578afa4a329a9c1f3031d0e1e03b8386a6a344c424887258e4a1f329a7c04903154cf603b9266a61b1ddc0c250e380ee0f0c0494f898eee20742e947798e9e1de27c2c04b0792024a7c1c57f0bad3d9e2d481bd0339105e03081bd2629104620884db082d30ae2be930d21ed25864b0849118553d5e99e90f68243207492e84351eed026607b812080d301a403a90e3013249bc7c14099a1c601a404c838d1f0a4d3c7c485ad027a3d9c036849122621f343ab8075028605247ab8f7f25be0984134871b0b8e3e2a9a7cf85068201d41c685c30e3609840a1813d1eae3d9c036849125be1d5c3e691310a92169c9748f8707923e02898c06d22614d3632c84b70d4a1ffc3e150538922414a9a5c53b0e8620229a4c5c701494d1e11b910aa687075c2ba5337a4921762871c06900ea43ac8fc926f21c54ca640e85d0a5cb11f41ba45378a6e415a946c7bb12af49242e845358b724a3204dc3e91eed01a604c838d01360f0c1e485351efa3e147c18f8100d216d409e8f6709220df43e6928512ad35a623484c492af050c26284691ead14d629a841d21d514d604c809b078643a204dc09b0a6a3e1204dc09b01320e3429a8f7d1f0e3e0c4ab8069027a3d9c248837d0fa21e1c9728d68a60f4a143e64535813643ac29a841d217114d60a48534a563143437f4535813643ac29a841d21bd43562bc85d08a6b026c4ab8099071a43ac09e841d2192415c0dd82652561026e8628099077a026c7c38f851f0214d46b4c1491efd211e2e092708a6b16a40dd8f6f2666206c7ab921b02723d9c264c06b25c9026e0a490f921d602641c68847077a4d1c86a813d00ce05bc0dd814320a635a419f8ff701ee01043dd84690f7a1f0c38c874f250a026c04b93030992131417884fd02ae14d424690d78f1e1d723dfc7bf0f75435686b81bb218d211e0a4806701320ef41c6884721da432c86a8265027a4162423c099077a0e3409e806721f2176440d921b028616a442392e520aa4ccc7f052eb8a12120286ad1ef21a94ac6033931b0bb7486c2ed4847a19a16a442352a5a4a60d5a94bc50b081947be2be819ea1ef00f495850ef8b0a0d72870c2c50529434e025905f8b1e0dc24abc5a90b6a437a131c5b90dae17a204cd33f04c60264022813d12ae3d9c7c28f83092201b40a181491eae11847bf8f7d04ca16d496f92a506f9255e9a8895700ea0264828c045012530ae24b90ee92c34164247905e92af052499f8263013204f40a189571ece3d5c7bf8f871efa3e149a48f8292af43ac4ab841d2191255e4b0841d21be43747fd90b90376255a4aec7cd0eae4b7a4abc81521c24cda423d0c71fee433499990ca84c743ac131934300ee211c9834263a67e098a230c0750125098e13190ea86b316e436992fc84c74d3c4294099813204f4875826306b23b347c08f671f0a0fac9a98f83092230ac0a18f5708d243dc6194359a1d60264131813d08c24d040a1896120a20194875841d21a63c147fd833f007a025c1f580f708d20d643de871912ae257487bc50f21cf1204785c4e9081d1186875809904c604f42308f0b12c1414620e90dc9e1701940a1841d21a6437c7828ffb067e00f4958857d012e03dc3de925d0e3220742a885d099db01d48fc4961883a415a29bc4910926439a230d0eb0132098c09e80770526212c0a482910a6e01944b090d521da43bc85e846121952586032896101ce3c0c7808f0b08c23bfa4b0d0f7217e09b49a64537a0b6414c82a905f20a215f4033881888c315f440c4263a3de01dc423932921aa0e948764099827a4d2c76692eb21d63e1404c8f8726823e0c324929681333d9c67693531f060d0403684910b4e25841be87cb0f9a1d5c94284c70a6a14dc0a181491eae3dfc07b803925be048c23c8263098a02640b1846126ab1dcc26a53539ece01dc149884b1f163df4136849317ae30ec1578290a6a34d04875934f8c92438a9a6c49317ad4d2e99f90eb083a039c78245db903617662ed85490bb14d260dd826509224a029a3d0cb21da06ec85e534588fa487299fc07724f54bae875933f25d64d049a1cf83072e3e129a0c077108d4bae9a08077003e012c99f858f06e60dc428783472686))) (q (q (ReplayFast.packedGroup 6 0x12cc0178c93193a320463c8c8518fa32bc19f930308d203dc04b806509261d2c4c6871883f307e40c38cb283f3061c644820d03f2020c6ef807b1af610943228ccc83f3061c644820d122235ec07280e919aa37c40fc8405018509ee0a684e709da01fc144827b24b612bc09a420d8386061c6448c99041a00448fc8ccd194e51f46b64ca7884a2444675420d8386061c6448c99194e0d1c0bb814d029e00b403d8d7b01ca083465f4ca7838635c46448d6b194e051468c4ca7838613c427384df09da1eec23487bd0f863e4c9428ca71aee06bc98f808300f6084c6b78d7b084a3332653c3b5105a35b4262925b092634fa64cc1871932323e6478d1f1acd323e6478d45194132660c394090ca2322c00891f901c63262645cd731942322c0dd8c8e9933326467a8ca71b5207146f84cf59b6a071470a4ca7883e341c0e28cf49933326463e841f194d08360a7820c991335946448ca08f8b1f149844d7b9a0e070c6754d739b4235ea6b3cdaf0386359a68fc1c51a3d35966b28d91036a35ca6b2c1bd038635926bdcdaf037a35ea644cc8b036e32226d0c1c5037236426a2c1c1038a322268fcca1037e35ca488c14f04220362106c1f9017907ee2cb81fb031d061e09e81430c9e05244888049030e08346d78d7303663642106c20d038206ec6b2420d9ace06dc6bd4187808a0124025802f030e4c046a28d1f1b5600446768db50b46012c6d0802f255e0ea43de8f930ea644c46d2820d25ea49bc1088261091633d4a22c06525bd4c060088049010a070469f8d19192615f46b883a92762122c248926f1ad9061e6a98d2d1b5e35cc66a80f7048237242c48d2d1c024c04044877b0162061a488c149029a0b2c26f82d909da053ca228d2d1b5e523c12a8d73036609046c8817700ea51b40168dc9090238042348910a8e30f340495445829205340a7948f288a07040db8d7b02ee01d4a36947300595116278814d09ce137c276814f1a7e34646b381bb1aca05dc03a946d005a12046b58349288a35c423494711add20e62488838a91f0124a04c1f528114e4e2cd939281f711f407d47798b0e091c3bc42198432037a071c21101c552369c981912917093424154898a56058aa43c579037a1752071c14f00f6038aa42c65109ce137c2a38168a907141c17c86f8a9030eb41da8dc4a8ff020c10653e98a0e4fa2a3ec4e709da35d604185c924b649c4681c1af096533366ba81c31c2932de65b8ccd01ca039c64c4ccd98f203a46664cb798fa32dc0758d02a433481c90c5119a2320422a3dc6af095d51e62da9288a8ef034c4ff54758abe00b2a2dc59500960f1ca2d54738692139c26f84ed028604f40a484811a3e12c46a28da11b4a36ac23494718922263aa37c1310d6e0a3aa36c14d029e0d1c025802ca8d719c433254698262052aa1ec0532879519e00c8574a8cb15a4311546380c60df2a30c34706920f42a2fc59528b551762d285d6a24705340a7856f2245516e2008370a8b3018ca2bc1bf011951560dc808ca8a715843115451891e1f22a27c0b3163951361f783ad06b5324e649805700963222649cc93009235aa0f5c51f03d5512e186832e818b144418080c48e4b123c39292c0a893093c0c65447816e055a308c6070c2215d2a22c34d069212c2a21c5950b2611faa20c6f10beb17d42794365888e0d941ea543f8a3a1ba427e8742a87b094c0c9543b868e0d2c20654398c1e18142ba46898cf21a242ba54378ac6155c349543587aa0f3c2dd9270a86713f4a13543189fa509c3f7853aa85f10ec28d942d89fa509ca15c7ef0a7950a604580f4857713a427184b283d7058c3b4853a83cf07ac15d81e6a84f0bd40588156a84b0e9c1d28ec0a847463c75083b323354ffe17493fe8327166c0c954218d5e14c4389541f88a21e3aa0ec63b28395036361940ca83b0c9438a541b8c5e081a196c32d283347f438454178a1a497a909c62f24261c32a0ac5c70355204e0e48812a827116c07e541185fa497aa07c4d909655036098828ea8170c6c295870aa813165c0c753d581fe4f520f2c7ab0f220792a01d403040d501e2cb818ca80b1ac43894c4b8dd21b9c62554038ee21e7aa00c197040905663cb873502b14ffe0e481e89003140c40048498cda21229fec63b24d54fee1eb83f4a7f319fc38153f78c4a1c2a309c7270ff9182630986090ae94fd6333921ea7e70c3c3844845853e21129f8c2f30cda1bda9efc30327bd4fbe14f832ca7db0d3c23f53e38cfa4f8a9f5c4e308254fa619692210df14f9e24193e589d2104a9f1c3030a1a1c0a9f0c1110905212617988490ded1e8e3d1876ca7bf14349e853dd8b320dc29edc5c303554f66428870a88af115c07e47eb8ece1faa9ebc45309614f563338258a7a703fc12d53d18c2e497a42cc85908514f3e18d92050e114f362e28382a79718bc38541658a52047c1bc927f02c94f2696481549093212412447e18e161f8421453c788a611fa9e2c6a10e114f069e083f0a787041c0ac53c18fb21d8a9dfc5c526554ef62cd818ca5470f8c2794f1f80aa4a8a783c1150d320a3a724c0b70c02392478381bf1e3d4eee3998426a77316440c653b7831a062c2ab801101494ed6040927aa7671d243b74e67a7664ed4037806d1ccd4ed69d98e8700d639aa9d9c05f00c2018c83247c980c2) (ReplayFast.packedGroup 6 0xbac65554b995a6065c5cd54b78a02055a9e5c527279552d609a814aa9670c3494754b185da489aa57d27509692b3653a8b2113d6022c0688acca95b1ec4903928ea95704541454f079a3e3c1c0b054a989b213a420a54a783c605f412d549594ea525455a54a58df2490c65d54a389ae4faaa50c6f103a60b8a135d2070f3209ac3d5549fa612522267ec52b19f952760388092a937500c91154998f660cc2a4bc6830bc61b92a4ac5070872208a91ad2350edd524e6e489eaa923372457254879b922c1aa40d30b029551f621c8379084d37c60458acd887233d2315c32b241205822ffc9d328e62b3220cc50705f2517c0aa422da272428413291668457033c18b85251be2058a04ec0d30622072417b86e70a0e02c44118dc90eba1d8c3cc87ab0e921e541028207045608b407681e903c616bc0cc862b083217fc01a809d0c2551ce067831721a551b6655945fa486487a9ffd3ff28b31e543b15455888e186432a5449886a03c2a23cd1b0ed5505e03f80a4a81b1a3412c5403a4660cc29fdc50f255d4e8690393a0a7e30d8420853e19a8a12129eac11502954f3e9039338a78b08bc68d53a986c64b929a1c2d705920b749a14df19be21daa9d2c2330cc94e8e12b825900a6063a9cfc6f91ecf3d9c4274e158a1e0d8470a847ea72f4ce418b940284d70814135815ca71b34b43ae538b8fb24992696d20702c5180617b85030c021be442687351a5949be360926ea6fb4b94008804b24e20f4a9a1d23b26860b8a9b9c04f26c94d8e03e83d0838f06540e35361a4660cca06ec4050aea009c06e535984660b8a9a9c34706920f3299eccab18991b362ad85570d994c7e53e933913a54c2606980d1140129865cc933914c14c061eb80d3086a148421452f380a20dd2330c6610ae94b961ea83cd00ee49c2969c07525294abe1b0840ca51f034429481628c7f18fc2ba526f8d7615d2932c43527f548be22a847ea3df074c9bb5133861248ba88cd21f01fe199c24250ef815232ea869c52502c541ce18681629f870cbc3d98fc1a46232aa7b8c0d124193d9e39b83309eaf074c2fc4e27809e4d4a70ec11f1c3314940b04e1589d21032700c111090937c69188dc89bbf1aac6cc4dd39696372628394269b6b0d842424daf8aea36846d5c1a5051936a616b81fc9b4b17cc1714da18d561ad42ba4d998c6a18e42ba4165862605921dfc6e9077d34d62898d3499130ed46444c798b6a31e26c8c5a9290d363603094549b030e7ca2c4c2b873230aa6bdc3a51ead1efe1d487be98fb0ea463e4d778b464352488c587122135ce191940c9ae314ac9e74d6f83764e9220bc3b5082d060601f81809adb01b49b04d6b80c24e2a6b3c04126c5030602880c0839b05c40e6478b82e21e2a391c1710e45359617a8d2c9a3f14ac68f4d19862a346266dc30119b532ee17c8cba80f701ec9c64d5f80864df26adc06f2751354e27f93f09a9f0eac9634d49808243ba642c5991909351602b93589a830bf4a0b4d3f8792434a425c083109534e602b91329a6b1bac20083f91f86497a696c505288d348e282832f2466511a68fc31b0e11346e17c85072462483c0aa93d5243d346629193c49a2b1aac35a86109a1b14bc19187129a0f142c22485469a0b0ba41954cf98a02509a655c5051955334e28c84fd0a7533466698cd109e5127624e816099eb058c9d980f299d7025c01c9118871714ec1c5870899cf135c2708cdf8d0a4f8266dc67f0e0132ee2838156995f0c7c1928b65144e32ec5fd93390ed648c466d84f50a1614346574cdb863e289c1928b6526721dbc3a48cbb17f614bc66d80cf0a8e10bc0784cdb863e32ec5fd852f0a8e0c7c2248cc4999b123c7b84cc581662fd265fc6af0dbd32ee18f81a88c43188438e4caf97fe2fd417c8cab8166055a653c3250c761c42650c5290e261c3c183862510b2058a203c6ad25a50fee1fd840709e5327601b857d105d057e294927f02bd326601a857f105d324e0308f66991315f44ab92c6990b01549724c8187924cf263ec1bb23dd31e689892bd26e107de2bf81f7272d293e03a85c7273d26ae39f88210bb1263606f8cb69223091c0c248e39f82067244ac265033d1f1633e8702880b0084839427b878a517a106c58926e507ee2be835a83f30ee4a2f41e58772100434e4187809e07ea071ce270c9e038a0adc0572811038e7138187029a32640fc817d0b2e50240fa8053289200440178057031a08ec071815b1926328464e8c81195615f41d4936308d21f0c3a7928510664c0c9848c850cb232bc13f928f0269056e0f2815b041a04fc6a9420d837a04fc6a041e59c0206f46c6415b82b634b470c8dc90b0a10120adc1bd2902346c6cc81e51b01038e71381f90b2e07d40c6823b19325124a04805700a612140178011009e05f40c384e705a613b413d80e3035e47e431884b3041a1f140ad8d071a0a339c6868cf9290207960f292c68f8b354c6a48d151a9e357c6ad857d274611a432c92f28e9720cc337415b82b60394668415b82b6124c70e8dd31a7215f4202d3a303cb4994981415b880a05c40b988e3112a26ac17a815b0dd20792202c40501ca337a202c05d090a10146968d351a4632eca4085a5258e119c9a6833f012e1f1c52781170e5510160728cd519b63314a4092c70cb21f12106c4e709da)) (q (ReplayFast.packedGroup 6 0x78a10ac7672a29082605895048143028410a82fb049608bc12a8111063a544c3768143026e4c24a8b828f28fe1b0435d86b1014a1a3400d85590b3216340ed83d105c6323ca4a8ad28143544c050824b063a17fc462879f04a64c2410a82fb045e09540888143026e545c147819502ee51fc2e3865d014a0084724898d1caa4d1469682091ca61a346d086d30de2369432a4e5587a616342f3868c9c9310bc3298e7707a2111c64248c58f3e2b4c53a8ad513a6533c6e4479f862e0c6453245ffaa262312125c0a1042a544c125831f27b64c2406f8ac7143e0c442ff8b9c8497037c12542098c4a191410484111c921e7c72a877119f939264f58e49148d39de07894df01e5395662c8e491695394e2c9858d0ca934b662194bf01622d22645ce851cee0704746424b81420854a899309049654c41888b9d0bfe06ac2de92d32a1917fe0cb85ff1f1e3df47678e51038204f47cc8f690c9e09a47cd8f9f03c21b4c5a34b9d95a629d44e986e705ee0724a978dc88143544c10a82fb066e02841178255021e02f400d81372a2e4d2414740a1866e02a410a9513261202849ed80df158e287c5ce931f0bfe4ce4a828a62973b1dac3b792310e9203b42ff8cbb15a52e6631b8710958f2e6c5b08a0129220a8618994c481430bec10a93092a26030c054824b2a620c4412980f101da028400980190022005c08780d9252a09542ff82d704660a8456840a18152544c12595310622094c07680f1018644b405e801b004a009c05092950bfe2b4433a82a08bff065c7c781bf1ef90a86042951304761a0c34282a1006a14d45638fab1f1e070c2d4857f07664c342eb45358c9e177432493770ae90a8634280852a2608ec7bf8f7d158e205c3698f8a84a71d14903825329d631da129c74724621d14903949319fa374a125cb61173a0c545cd8b9d140252449649488842b544c2cd8253031e004c0088049009e0cdc00c824b1a8a05d406c853505424c2410a85ff014a170c36087108bff0a3435d926f0d1a18cc3a884e109ae1202150c5350b36544c0c78013002203641298049009e0cdc1258d4502fa0bec462952b042a0a8405285630ac21a340ed835905c613b426f848086b313ac26e84808543544ca8b828d0262197436383590ac2076c2ff8c8b054233dc17145ff8bfe2b4a150cc8b1ca633cc171421586520a8405282150d6a1b8a150c26104760a3436982a11f563d6c7d187bf1f510a8615087a724ba2e646968e53016229d2729c1bb03723962696cf591f223e643dd8f9697333b2476d8ed30f763b62462cb9d14020c6ca4f45358b36544c0c7801300220364024804f066e35140be92951caa3eb49848b990a6a287c4628fab1ca63e8c7c781bd067e05bca5a94b8943f2fbca438a1f0eba0c5c2948d2c918b54b456988c5119252d604e8a748a6b19243a887110a6214d27d6cad12a4e54aca9881971f1e54a4329952c9cab544c2cd818f0092013c009801101b2094c00a8337005e35140be86851caa5084a5a4e55a52a39542fd86510c9e3eb4a9595312a522b1c0cd81971f563b447d18d7b1f4d3eb65cd8ae5292202c43b1879503cd395694a95272a5654c472a8ac71f5a3eac7688e531f463e3c2bc85a9075a17449c7c3ef271d39563298e551da23e9ca99c0eb1ca554c65f7948717e2287c3ae8319240e33f2563c3112a5a2b4c53a89d3158e1b9c17c8cf9039254be135875caa5b065c7cc81c51ca154ae0678a63292627ac17c8763016207243ca81e29cab4a5432985e708224c24a9494b9292a06e40cb8e351cae39541f58bdeaa533b3c7ca80eb1ca1549e5b08b9d062a527e5cd8b9d1402527ca485525886a549224ec4510a4a1272a92c0d301e1548e8fa80f4a96f0baca5b47e18a4e1f82a90c2f91955547ea8e8767109e4fd2a8ec0ff2a370be491155198bba1b8aa4fc75d240e527a391c4590d5219d49d247218e461c82a8bc22f051553f605494fca94b0be428394a4aa2b213c37d45ff8d3208bc2ff869713a61b0c6b88ad4a88f1a3412b45ffa88e17faa76d4ed1d21544e11181689967344465980e519c554466df8e21038235e2a87c1c51969543672e8fdd038a3ebaa85c0ff04a954262dc86c8aa0f01c4049801301b1541665d91f501d949f6292831b1a32047c93e5503996a06e46cf5501827a0a3aa7fd1091d2206fc86254fd8e6a32eaa7dc22f0d620a32a0ac6250e294f6e9ed94150e2153e603a9348a9ef01d438d54f5871a175aa79c32902d153c623391548a07140c1f686f8a9df5054936929500fe12d2a76ce83036e3b02a75ccfd14c5536e07f94daa9d31ecc67754b9a9722fbaa73c2ed0ded53964f58cfd15c9538e655942716595386180871ca9bf022c0588b20a9bb1d7c3d954db8152054aa67d2c919f950a61758fc298af2b4c5a482b304b605f46a281e70bf61b942f393651886013ca67942918ae10bc20854d98d0a044412d4da985fe36a412a54d78bce0f4aa6ac6b124ee1c0aa69c61719b5319607f811102aa140463254d1a51e034491a54cf887e50a2268d207019e09ac2688162a99b0bac18594cba80632aaa64d2c919554836292920c8bff17fc53e54c7a4561c5aa62d2c9251d530e07f811102aa054c28080b1166d530605991f6a97f022c07654bda79e1ec2691c2eb1a451c7630a871ca977) (ReplayFast.packedGroup 6 0x3a540d981bf19153a5688181b51d2939fe86690bf037239fa73ed5591cfa06dc0e18e8a9cfb39f40de90bcaab343b475b81b52275555e2cc868caaab08c408580fcaaa713ec27c8a4aaaa313ec27c8c0aa4434884199554f8a3e14f2a23c17502f6511aaa6c6671ecf0bb47b394e6a88f15c42af9446aa97147c18695498a7a1da40b14a21853a28820f5c31703d5204e40989e0aa8f0c2c6778a6113dd5516221844116e550364a1940caa87146424c55419f5a54fe9648e1ca80b007400881129f1f19cc7c7404d8a220132071c4df280a038aa9ec51114e21c0a7facc931fea105aa9dd4c301b93e6e7cd8a9915120a6455355398026004406d4661a45619842795003a006406c0db8ff6a8cf4e4c2cd9466847308e4171461d8c3a54de33d8700a77b4ef4a0386fe8cc7198c11c427184520c4c13853c385e214049e155358a2211faa98c5930d2954be3429378907b047c41e552d853e4ecaa95c115224954a609f92b2aa4f05243715515836e3ac267ec31919f954369de94070e0109261148248a9e70bf43e254eb8d321b6aa72c6a908b212baa71c6a90d6618227d2c5c51f49537e0e482ef0585533e17592268c430c0c31054c9a9924a3aa65d20918ed488e3d1876aa40b4814911424985e2092298cc599263109261248faca987009400f80d8a97f1abc95942a1854232aaa5ac2790905529e36192b2a93f0c349d9d4ad065d2e761878b9c82530bac19841258bf6199c37d40078252001c092524385d6532a6a9d223243e03fc9d9485d9f5a490c6a947b985f2215442e87a30f7152561788330a9271adc37154918f461eca3e2c5110f8952261eb8435085109260838248a90f011405f545f8c2a1bfaa0dd20710a23954a0580c7283520c61cf85b510614fc628993f0a8931c34a0dc6250435505632e86c8a4cb141493254058bf650429f8c61b27a719ec37f52e78b7615d211ec67d0dc9013633e86fe8047013401192e683c708f40f153cb8ed64a3a9d9c66724214e8e903938a8f470be43d1483d862a1a8441e8d188e570404082872aa7170c6c947535d8b2206429acc2370ce6442a99ec31b29894c7e35b8131091251fc25a530d888e4fc2984c64f0dc54a7660e84e91ea9485e33386de84a705fc129463d8d0219cc31e47218bda1c82909d22321a24816123921e9f5b0bc4280810702a921262838107109138761898e1c9f57091c8014fa780ae4d723d1d231241e488c122921e84e3047c29282710f4605827cfc2ed191f323c1954f9b9f362e8c14f8bce9f370a6c14e8ba88f4302cc10a42498f4209227c7c6810ae9085628382f9042a32ea7c5c04f26dd3dfe0128017017d3d661a6834708fd3a4e027804d04a918fe78d8e9301ca3e9a31ec63d0c7d3c1e7e48f3d01ca3aba769c027003202f2746c52b06360582742d2c919f139de02284609cab0c6ca444e538a1e105427484869abf0e346af4e49a46634126e9c1bb1d2136963ae8dc899e30dfc1e94c7786120caa632c66727a5027604e816898af16442c6825a813b088404e4c2188a630761b09272973b485c385426f8f4609ba5c6d40b063614ac9024b8380e244125a5c3150a4e1a843864b47845e1a0c33a8dae962b481c566c313251d2b1e377935894cb0c049fc42b18a1e4a7204ec09d056205a2530c2e9066125e64bc897d0059287e295831b240e214478349c5864650124a1c2550b3609623cac2651c75184e12b8597274507a6293921281434ecc076409d82d2027418080a1018a1c04381871d0bf6135c30981e90f2a19143a841e985ea02c40e48b8d28b207a23cac61301420274180870309ea1c042fd871d2a262d2c18c87950ed653923cad513165a02cc3eb92648c27028404e83010e0613d438085fb0e3a0314a898ae5170602c45c6938b0ec50276a79809c83370c3c198419983360664309453586324f2a129c0b102fb07240f1409d8142544c1298c1f16d62c5437382f71b9202c40e4875d0ec61e540f1817d04b614d412b82c5183a37243ae87990392251c4a18137013a26345e78c210bff1ac41474535844e08bc3d58311179d094e17d80a104a60c7c06f85ff138a14d40e48a65240e29824e2c0a12a262e6c5729491158e28043ae822f240e271415f928e8bff4c2405095131b4a089c1178ac7143e4f6c1888b9d032e33c426885ff05ea07243d58a648bff27ac2948acc89a3179c372425385f617fc12984d094cb02c417a95130eba1e44a6194a689a30284a89879f0a6a0bd40e489c5044e08bc26881c905ea1ba43d582c30eba1dac6e494ea938b02c417a951304ae09640be824b298514d6a898b4684a717fc17d80a12a2636943cf825302f6089c16b8233045e14d417a81c9138a134663b8dd314ca13443ae49c581620bd4a8986e90f561d743c88dc918ca315a29ac79f169223a44e28b4b29ca0be43b592310dca538c2f185349b4b095c12c810f26ca1b92050c0a102d1323e910921e931b0c64069941a918b171436440a181421a2c17d88c5191e2632103c317240e1e640b182070a2e5052647c71d2612323c5288a470a0234b621a8822991f2e345f8d3cf0eb9134690384d119fa2fc25c6c2f519f24cf24c6c8c50d160bec5c680b119f21d8c3a4871d261251245c148c5aa2619fc5a346c18cce1aeea2f8dc8863b13443ae424ba8b2)))) (q (q (q (ReplayFast.packedGroup 6 0x93c7c540c181821dfc75642d985b20b4c1454c8184ca241a3d3cf6b258900ee01d87a700aa012c36b8653071a5204459c8b3190246d41cd91cc99030e7c1d891aa91673aec75a83971d59200ea7f81b903663a0a3d3c03b002216e41c68653244a0ff61fe91ab230e0e8c8da47a58482090c82744a7848608b62358a86807700ec1168653094d1dfe8c383ab2369129e2538ea11d760e8c75a44a7894e0ec41d5918e894f465c1d391cc845b1b4c2f1809f0076129c1c6837306e2143c3bf8ebb23d246d4923930b227e42ac0dc82650c9e08b421795df2b9a43c401a93aa8eff0e3401d84a70efe0ec4116c5e306e60dc4287809f0dae1b4c329864f2356475caef930b248e573411691392b3643ac0dc93aa8eff178c1b983710a1e027c3698ec71d5a491c9858e911cea01ac13286530c9e1924aef8ec52b9a16bc741824303660a8c3bf931a894f129c1cb839f0ca63ad2253cebb0736200a060c0c11d760e548cb40c187220e7c750403b8076030432983fd87fa465c1c791cc87fb0ddc1cb95d4818300ec0609187236a0e8c32995d4818316e41c6932a80770e341fe87a50bc60dc41b9809f0da6438c2308f85293a44ac7e391c11e76016c039909904ca03049d784a7007606cc9d540c1813e09940b78f3b0a1e178c36986190f4e06cc253935d0ca603023d3d1c10f4e0644253803b27551e9e22f823b05fe0444ad59037116603dc67547a587fa4e1487184392355129e64090e887fb0e342f1809f0dae1b4c3d393851b7a0e5c8eb83fd094e573487544a7a70a1e942308f8500e642841168491094d36f69c291cd0c92106c8f248038ca647323d3c38d0bc60dc41b986d30ca6143c327814327cd1e960d984612271129e0368dfd1bfe0a8c3d387a50eee486c3a98803024e44e4001935f26f643aa1fec23b032256e2060c41309d2337a04fc6d722e24a9404f80c11d2e32048af83972bb103061d895d8813f1b5c04f8e972bae1b5c952809f1d2e32048af85e322e21b4c8bd83c92bb60d1c2dc83fd00ea03021fed3510b6a16b4884917902ee53dc6ef9348818344242da9350813f1b5c04f8f2301d6576204fc6d7254a4e148b3805122e253c484083fd22be1244369917b01d23ebc96e809f2212030483891770f9616043bb95cd225a43440ee8035036a060a1fec6d72bb216e436986d70bc64a94a7883bb010a4afc9ba842f2bba0dcc6de8dbf2bc20ff4253847aabc34a942f183bb0da61b5c04294f1257e0dcc2dc93752bba11dc2878dbd1b7e577c1fd84a7894e0e0aaefc5e30b72104c9e6926707ba1aa420255dd810a4afc1b9850f24220e0aaedc45f08d60dcc02a9022a9e34a9436b94f122be0eec98554f18dae194ca789166ab9b07cc6a252a58dae45548b886d322f64a9474b8d4f0f8e1d0401b95cd0ca6459caed908100be023407480eb1f5e3c8c96e9109036a43449b9c1f326e5576e36b865322ce4a94aed8385079d576e985915f29e3192420d9178a54b573436986d722e253c48aa917b254a57663299166a54b57642c2864f22ee0fa495250718b6a41c2aecc48b2682457c24895d7827a4202ae6c6d722aa45c42dc838d2b9957568c78391235541b68368184aba703fc18782ed29355746a0191f0a83312ec669511b861e148ca0c819aa11b4234132911aa9e353c48bd55cfa462546aae6c39107563a5c995915eab970b14163930b10960a2aae4c50908fd571e1f781e115e1571627484db08fd570e29693d6ab83142423f95bf89c2151aadec143090956eeac89050a54b4a9426255b9a1d6475c1219166ab6f212c35b92f4a793141c17c93c8ab6b142c95d8546ab670bf438055b18a124842ad7c2b509a156b6a8d92c9a5920582ad5c22f054e4de2ad4c6150099569e17e871cab4b16ec1c1432d861e0cb2ad1c5e10799568606b8858ab3f0bc40aa559d86320e2aa7dc2a929f532660e18c989b0300d46c0557f85d655fa30ec3030c39244601f8910ab3700d487552e9867e4ba218ac31516b156561759594a7b314749ec853a96c70c3c185830916c55666abb955f1d3a0e9475b547585ea055a978c13125e14f86088868527c25362a30d46128ea0f52abfc2f52afd565e2e286d0a9b30acca6c41ad82ee06b2acad31302ad08c60858230ab2716641ba41eb819e07aaac8c01b002202f2ac7c5c90ae94bce20592f2ab1b0a24257558b838606d489741d983b217e2abcd5772af1562617587a8aaf33a74abc8eb6a7b34f644035587859e0b1412b558580c220daac1c30f077d560627d84f9158555fe17c8b18904713f4411557d80a20dcaabdc2eb02ad55deabb9191072a46b2abcc3931d4955de1d083ad22fd066e176819a8463116c11855758262545aab9c58d0b22095aab8c58f06e5304e27d84f7182548269048a60aadf0c3c7b3556d94a612ec52d438b8a3a0e2aa32c55b28c955ae307861506e955a670e893ea6cf165c9d6423184624d9aa29c55728a5559e1868330aacb0b3c88540d98026004406c556388b21ae42594bd397a6387460c5475a8ea0dd2ab0d2311ac9557e8d091c307423abaaaec59506d94bce2ca92f2aab70b3c162825c944328bc51089d4aab301dc85fc049012539fe3b481609cf30c349054c8b9cfe3a5473c81b70386322a74ace7f038a06ec6454e799cf206f485a4e7f9cfe) (ReplayFast.packedGroup 6 0x8746e884c5226235740a0821d1c2207942d390bf1ba213148988d5d1b7206ec6cd82890ca233b4712818b1c5513160f287cb0f9e49744108d671a6e051c6dc81bb1b3619446768e251aee38aa10ec21d098a1a943ff81e50b4e384489887cb24ba051c8f247ff9c2207942d391310f9e2084275837709ca045425886ef05aa1bb416d828b0da216fc3ff81bb1b6e35dc9c247ff9b06119c9a846a5843a42fc352813d0e57350c0dd8d468d4b169c70881e518c205040a3928d1a2d131610e90bf1c22079435284c508ce37546a581411031131610e86a51c22194c39587ff098a31860a08d4a898b123c0f284c50fe61fc492e8f93096e000496047ff82823582395c4e506ee13ac25784dd08fe1b843958c610376123c6ce44c583ca1312352ce11217e169c0f292b92261087670890bf0b4e0794a26821d22621f343ff8cb908ce11ac6ea8d250cb21a94130826929ee368c2ab917a997307949a8421d9c2242fca2681e5197205046b08d4b08ce123c10e8724997342fca268cb88e5713941bb84eb095e36ec3958da29973194c70886e109ca0ddc27584af09ba11fc3288ced2176062c716872b1b9d062e85f804903ca0b3416d8d77084a17ac40e882719d204e412c81910316155c0ee81f3265e180c65c83ef19f533a616a82db051e33a410892d2a89b169c70881e50b8e0a24a26913119da4cbc6ac842519d151362d381e525714fe60f980c2a727486c37886ef0dda22e455d85750b8e16fc6c18dcf0c5e356a6c5c4ef09ca137427586511b154e2637786ed0b8e09f436452a5a54a17529c0cab9156219b45415373828e34aa6c5ce051c4e362a9a4c28d03722a4240ccd831b4601bc40c53058ca23292963c14119694a9665a81bd1b3d47967188dd9289a34f28bdc053270145de6d981c51949459e3288e12a27b06f46cd50bb89d6137423f84e506ee12bc7128dcd1c0a1cac8f64ddd837242ea6e1c6ef0dd64e741ac868c9b170fbc668482b9bb238449638e308e57119c2478c6083cb0e340f2872b10561a748bb483389de13742078187081920ae415937309de13744198d45081e193420a483389de137430c8653082520ae415872b03ca328c6f0839f22f520ae39581e510560e848f2482ba692325a395c1e500921cac9ae8fa7105644f46f0482b83ca1cac7d3804926ba20ac1c98832905744f46e5472b83ca0e34415872b1a13174c34e482b83ca34244158d018ca63782415c82b00e607946a680751b0e01c468082d505b6362c14b81bb1b1f09941458d5181a2272a684c82b047601cc03a8d09073a362c6c78d5104ca06ec3d34d8b83ca0e3426e84eb227a459c9c886572915342641580710ca6192c68484251c2d20ce1c88e02905701243a5c38d01251cae395874b1bba0e3c6f7474b87460e446ed472b9b82370c1cb8dc683cb0e340f295591065174e27784dd02b6573420941e583ca173ea7f8e2083cb1cac1c683b3076a173c0f281c5037a174c93a8d828ba70d241bb86f109de0b8427284dd02ea015c6a2859d1f4e43c434e939103ba52047d2823b0b820f9422f8d8b1afe36746cb939325c2366c41586590e9507966e390f10b82381c87885a10ba61a741f28d4503ba207441392e103ca056c6fa41e583ca3812705c6511b99173e395834906ee0e3437884ef05c2139426e81750aee173c2bc94811f4a362c6e382d505b63e9c9c89305049e1a141468dad1c16326e1338a9a90671caca7f838d194632546a2869d106615e430c8ca4906753fc65193f91936154c3958c9521e205d42ce9481191a0e349c8845f0b423e9c11d94ff19464a944158827106620742e981bb0cde32441278cac993705d43958c950b3a5204646816f21e2170465484e50692137437884ef05c23e9465885a11f4e08ec1c6805729fe328c9c48c9b03ca4a94652882b105217ac1ff87fb0cb232b49c98c910376099c15152a5a1e21704654869d07ca35140ee81e525c23292395d2a5075a0e341d49559193d15563958554a54b53fc9528ca3071a5562a7fc1750b224b9aa78c0370135520637886ef0692563a462c6ef0dda2312a26c3931a914fe664d9389875e327a982c5790af638946fc81e51bcd20c670184251a1234bc019883103fe4c123e4c6ef0dda1b1c364848b04c24bda018c48b1c061f24212802f006234249c48cd6a5ef4bdc83852e78de21bbc1a492e68d9f013c0f986cea7cf1bc427782e109ca13746ea8dc106923e9207dc05701f520de6ca91ed1c0a01841da8836a70b19446d95375806215e4a26535f87de0d6a6c5cd8b1b06361c0f28d94a6930e7464f531d875a4c72952c3ab1c05491e2bc85d2a3cb0ed46ee517b9c060e8464f51799bb20e5465a5177a2ee327c6ee83951b8d45de8bb8c95073e37028bbc3910756325a8b3cdad073a369a89ed13d07260e746e3513d9bba0ea46e05139827a3552896cda700de35fa895cd8b00de376a894c5bf0c8143c637886ef02ea0d1c2ce8574a1d3160423383e906ad42fe2be857b1ba142669c884452731413e17e87029f8f01d485f4faf8b3256c27c5c57d072644f27b5c4670b0a19ba352c48f0b621a9279dc5a90bad3c8e36991289e17143c78584869d23093492b48e38b52238a741c30d0a3e1ea273ac3010a1a4fe26fec7b30f6e377e918920f0f5e36f638f921e8eff)) (q (ReplayFast.packedGroup 6 0x7942e8424d883a168c090857900f607946e08c97096e255c0f28353199607cc3bf92571bce09346a48d26896f00dc2d1857903ca369c0e29317103a49741a981fb19960f949fc441d80f603846f6435589ca13ac6ba421da9023472090c07b024219446f14121a9fe459c1a486f10dde05d409085c10aea165c71441218ca2373471185a301c2329401b81211b9a0794702821d1c4a4e749998d30843b12dc9248f6e824319440708ca5006e079437886ef02ea45dc0de8d950b924bd4043946704c209f46ab8e2523da3814249934c81c30f04aac407b81c201ec6ff40e1843a19241aa821d01c201ec41983770de21bb42f08e21083a190c3678cc1037a048463d464399e606f40dd8c7f029233da1aace210dda1bc410e85e11bb2107487b925d103a0d522f0c2130b8619021aacdd90afa169c03d837703ca344c09092a4854720cc0fa421d883638ba0fac6f10dd6165c0fa862282430124038947081c3376403d883303ca1bc4377817501c208742c8812107d217845574121843a164409080ff00f607940ba82a306b21bbc375868d0d2a1b4c11d8def1bf611a426242a381fe1bc437784dd09d6121c6fc865708da2304321421d81c2160c090804100f6079471085a70baa4b6440e846924ba026c6f740e180f637fc09080ff00f60ddc0f286f10dde05d41ac821d0b3603841aa86e108d22ac446082a28dc31bc43778e030bba179c45c857486ab13bc27284dd09d6169c9998c2b030f38140c38cd0843b048407f835900f60ddc0f2821d0b960f34558846908da382210ec12101fe0d6403d883306ee079410e873b08da2ac446083cd06aa1bc43778175030e165c66b86438bbe15d210ec3eb157a11b471286e10c86386a090c4dd09d608749ce847f02411cee712818719b9178645e85e08caf2ac42338dee8243048410e807b273a37e41bb81e51bde119c5588ac90bce0f321a9c03d26bd048610e865707d20fac1a9812086ab16447138cd886a7014c2c88e2728123362090c3eb07d2079439d8ab106a60d540a187c919ae04847c547c9830e384c4178ca48e7701ec1bb83cc8dc3106c715465780f620cc45e81e5155e0ddc37886ef02ea0f342c885e18aea1784560421d80f620cc1bb81e51a5216145578359043a2af469583cf08ce195c69b458587d20fac2a4cd31030e32f210ecd2b1a4201ec1bb81e5059a1bac16d817506b208742cd8591128634dc1e69380843b0ddc37886ef09ca13ac10e84af1a76123c4618ab3159e0a8ead18574843b08741ac83770de21bbc27284eb054612c41448d1d0a9241c469787cf104235ba2a4c6f10dde16e42ba87c911821b4c2338d368547230c55985750b720f3210ec48b1a521bc437786ed083634cc2df85750d8e22e40c5c5e726a501ee708807b0316169c10e939d05464ccc69e42a3843a166c37786eb1c224e741ac8695049e062c2d3807b06ee079437884e509d605d46928da3054612c46a5806d092244c463c88c30f9a360c2ba87570b8e4b7c1348dd4854708742cd8e11273a05d40f2865300f6349409e837707a2325403193150e763e4c9c9882d1ba908760c585a700f63844329837703ca1bbc26e86eb0dda13ac0ba847f217e08746e885d71036207c7c983ff2262352c2a4846b1a4a04e41e88c95270220b4a31823b049a37542458da327260a8c2ab92988a93374427584dd08fe079416682db15620f4409c8d25028215246d1421d9c2213ac26e847f0316169c03d865306ee079464e821d0b0a2ac41e881470dc2203440d93331f2644c40a08d168dc3169c69b87bb0f7a3e4c89881411ab916162338469195a051c69b421d831601ec7088c9d0b4e079410e846708d232b469b81391ede357440d8f932261087627584dd08fe01ec32986e51591062e03d8e110ca60ddc0f284e509ba13ac6e5818b08fe386c2338ab107a208742c28139096235542488ac48b0b36c470d82cd05b634bc2a4c259048a2a1a0c5c6531b9601ec708837703ca4e741ac8d2f08d22ac42a483d080f7194c03d8e2081c3166c6e1407b8b4e038470881e500f632540de8d830c9619446e78dcd1aee206c7c9882d226237541448d4a80f7062c2d386531c220ddc07083d10dde1bac2c2807b0d4b166c9ce824f06b21a5203dc6511c22169c070807b1c4a3224652407b9c2203842d3807b0d4a44f465646a5991232d203dce110c9632d40f286a51c5635dc40e925d26ea109466e807b1a1d1a962d38c888b0b324432891770b0a32246dc458583ca13bc26e859b273a389c1ac8d21082a1614661418b8b4e194c708837701c20f440f284ef09ba07140dd8c95191a4c14328818b0b364e7471383591906105463d858588d20fbc614418b992a0a5c1bb83d109ba13ac23f8cad08ce4d4461b8c8705121b82070ce110ca60794024818b0b364e7432b818f0a9203842be85851a4206ec68e865119da07cc6988d33197a35dc01e938e81c307943298e1103164e7432b85490b4e368c70581bb1b0633b46e78d7710363e4c89884251a9633ec10880e08b0b07943298e1103164e742a485a726ad15266e58d2f08d204f46aa849126a215249d844c5891e4944392418b9c22194c0f2818b1b96386c89c858509224ec40a18d2e843b16140f281471a5e359c3e19285028235542488d68831738440f285a7217e) (ReplayFast.packedGroup 6 0x348470890f103ca07d210ec0370892112c34e41f58b8e35fc20b81bd135501ee01b859d09ba13ac03d917b0906048203dc03700f604869c880e1888e4e6203dc0371f4e0b3416d937880bb087403d803721e2017409085c706b20d4c01b8fa70dda0d5409080e10d9613ac26e8cde81c3017401b90f10242171c35a85c503ea03821aac03721e20484359835303ca2adc1b084351581048602e8353043a172c01b90f11f4e079427284eb1f3a0d540908acf156e0dfc2574121806e038403d842f083a34240ad83bd0242378a25bc2f927d1107602e821d00f600dc87885c306b3056c6ca81bb1b650d5620e848b06b20d5220ec03700f6056c702435981c200dc1abc3bd267d0d5607083550922123c09e8d6086ab37a4249813d1a990d4e21780370547174c9cc421d81c201ec01b82a307920872151c42f1a1200da126c037077a556210ec15b1c250386070805d885e017401b40e181c201ec01b859d068e1bc427782e109ca13740ba815b1bc632946d994ff29023e9441b8e1281c301ec217803721e20ddc684815b01c2048620d8e2281c316dc1e9405d8ba601749cc407b80f610bc01b90f11a1203841e494ff0b6e325c20d8ca881c300dc6a2821f01c210bc2e993991a1243c416a82db00ba0f4c09085c72a024b4a090c42f006e342407083d30ba64e6402e8fa7059a0b6c090952f03eb139416a86ed05b613ac09e828b030f12c43654121806e10bc2e9939900ba0384ae68fa703ca13bc27284dd09d63e742a3812107da332c66b8cc119c2334466181bb25c5048621d8c5481c300dc21785d327325734684807b1f4e16741a386f109de0b8427284dd02ea52047d283bd191a017463d8ca319223e741f681bb158101ee217803721e216741a381e50de213bc17084e509ba05d40428d092b9a174c2ef939907a60174a408fa501d6335c6608ce12b0a330a02ec0370b3a015c26e84eb291900de02e80e129fe01ec0428037085e0f5493a40e180ba53fc71080e100f600dc217883303ca1bc43768579030e360c0de8d910242206c0ff921b03ea0fb46638e270d9e155c67d8d6b0c82373a0fac05d29fe01ec0428037085e20cc0f2821c830f079403d80e1006e53c492e881d1b22367a070c2a3006e03846e683eb19b201ec217883301d21b3c68540e180f6021402e94ff006e10bc1ea805d29fe01ec01b842f1066079455781f51c2606f493a8d9480f7038403d94ff192e4ebc0ee8dc10b2200dc217883303ca07d47138de31996160c1f483530f8220a497086491bc9038602e8037085e20cc070824d030e07d465241878546061c66c8037085e20cc9fc4187830e0d5c1518e0502ea1bbc37883491c4617042ba859b1c4a119c1aa857d006e10bc41983eb21ee497440e807703ca17442d484b71b290a8e01b842f05450d5e1a486f10dde05d46e68dcf0b2e17042ba4187806e10bc419818703ea37320c3c5a3006e07942be85d1103a497487b81870f760d5c39d939d0a91061e27784e509ba13ac0c3435783ca168c01b857d0ba2207492e8d4908ce0d5c0a1858486ab13742758359273a11fa126c0e1006e10bc41981f51c2503861a4803703ca1bc4377817501c209341aa8dcb1c2e17042ba859b1c36380c87487c30e9e04f40a181491aaa34bc6d8824526050d561aa8dcf02ea1bbc37883490b8215d42cd8dd103ca13742758dc708fe33b46c181491b4606ec40a8d4b0272368c16682db1a4a250c122822c86ab00dc03b842f10660b5426e82db09d605d41f483550b924bd4a40859b08fe47e47158e0708ce49c4627841d28dd12de0ba94810b364bd42e49271083a4a44627441d89ca13ac92d8d0286ab07941aa8d97027a05246ac88151b6d0d5601b83e90af2367c0ba86ef0de20d242e085750b3600dc21788330b520d5414b81bb0dca2b021aac1750dde1bc41a485c10aea166c01b81e506aa255c7bb435583ca01044ab81e506ae0d542338d37028e190a1aad3731b5909360708349006e079437886ef02ea328c6548c950b8215d42cd8cad049a435440e925d21d2327a126cca30b52323404191f8843b0f5455740e1806e18942fd842f0ca900de01b8dff00f6038468041fb9b4e0b5416d85b90b7a37a49a48d8681c3173c01bcdd91bfe00dc03d8ded01c232d201bc03700bb01ec6f64037806e37fc02e86570c9638ac10e8d970b5207ea10ed2f504fa38b42d281fb9912381a090c1bd00c2238a02ec0371bfe192c6db81c50692381c0f286f10dde05d402e859b273a15d469985a1264101767038e2b266e353a01bcdff06aa093420e85a3024232d425b925d0bc204842bc807b03ca05d432181c50baa206c410921b0e7e00dc6e8859b29024f9c6ee8d82806f15e40f2803706a607ec02e8e090b36362a02ec1e5006e07ec1f281c50f76363498e805d043a33743678d0e843b05d42cd939d0439190e6d18dad1b721eec9ce8d208bc337fc090841d196a12dc0f285e0896f168c2bc81e526510d56126841d0b4604842bc81e5096e207440d925d2436195c1aa8643192a32b41a98d4918f61a9464146438cae4974090857903ca190c6b58d831b360d4c6a48cc11a3a1a960f98e908c87048492e865703ca17842bc8d9b0c8607fc64946578dde1bac35246439ba2343c1a9807d259a33722f0d25d0cce20aa25bc1210af2))) (q (q (ReplayFast.packedGroup 6 0x22c0498ea11d5a056c1c987c11d8220a432392e11d890a8e153957483eb07ec283853f0a7a12fc28b851d078a266c4c78355134506b60fd838d089903760b881730585002621781fb03ea130429f88092462546c907921f08c619ac0818cbb0072520c40587d3100e0a8c42e85070dce0cf428d878f07ae0f641ed80dd035a218ca188603104a1c64004837b076d06b6907921f0cce48c4a8d80ff0aba006410f81ad0566063c12d41ada86223b206ec507085e07ec0fa84c10a7e2024918951b241e487c23188070dce146c3c783db07b20f5c334866b02060374430842f0a7e20249079483246232eca8d803903f60e341a4833d0056008400c80272862180c4128719242a024c45781ad0ca6173480840dd854615cc2b585650aba15bc1a380dd01a63ee2151c85d085e103c12688090a7e13120fdc1fb0772062c4ca81f590ba13120c5c1f505460ee40c584170032009c05f83590b9e093420e45cf8a8a47321acc019004e07d415180bf0316173c207824d0ed63d340598e0d06b2262c9c5888e8b9f006401381f5054602fc1dc8417083b25cc059844b1e890ee61dc841d03f607d41a4802b004200641a380270a1e25e44d895210bce1d9c1e8884f243e199cade441d868e0d3420e43c5868e0d34939951f07890d561a4834d28f507ee20b8507066a0d540fd81f5068e2024918920f1976520c05485fb0b2f111c208435583160d544048591a462483c65d83ef29050d5620b8507066907ee20b850706aa260429e851703f50d560c583471012103c2e741fb86920d3429e85190a3a25dca3d898a8317105c10e82f90a0e00ac0108019068e009c0c5835503f6202419a897907ae32ac2c3c0b327810d560c58355082e087417c8507132a25cc28d853d0a2b3f04404418b8316111c0fa43c58a1e3d621aac18b03ea111c22f8355082e087428386f3068e14541e2851b0a7a2024918920f2a36487c2358dc71b8a48aa1aac4170a0e135c28b83c50a7a2024918920f2a36487c2c3846b06a9161e1a583470a2e105c28384d7078a14f4404920f290617ec9188cbb015210540fd80b312e50f1620b821d068e0d34262885d132a0f147ac418b8b0e062c0fa4587882e087428389b10b0e105c10e89b10b2202a405985968b9f07ec4b945978a0e0d1c4c08597082116462c88417043a26c42838587997648c42c34591816616422cbc5fb290621343d783348b2307d422389808b0f202419a421d8b0e151410e4587868e463a151c4450545105e20b81f48a93146c29d4417885e0d241a383cd0bce105c2a44585861e0cba20bc019004e10bc15180bf13020d1c05984171e611526217834706920f342f3843b13610a8e28582a2898b027448c435385f248c49078503197507ee918920f2232546a0fac1fb12ce10ec0fd89670a0e0d4c1a388092462483c0fa951b243e03fc333848512be103c1aa441d878a11fa20bc3eb07d25292207d231241e546c236921e87730d1c1a6850907720f16a8f848083f70d1c1a683c512b6142c0fd895f08fe547c93941fb8a160a8c10e824d1c1a38440fd43c585f200641a3802707ca02cc65580bf0ece213c90f86670772257c798824d1e990ee61a3834d2b910d66376852f24550d561a3919686a714f428f888885470d2c1a3943b081e17ec127c0a9294909362338469083108761a38dd71bb207ee2a1922a83eb483c9188347243e546c33380ff08d612144af41e586920d1c1d8839f22f9056e236835e8243161c021906d1ed5038602f803528ad01ee24093dd09050176021835c806f143482740338b8a2012018c037006200cc22f82a2806700c402e8def006e43c40f280331be653fc2dc85bd00f500ce018805d1bde00dc87881e5006637dc2e085c30b7e01ee6ed912b0e4a37ea019c05d006200dc6a281dd03ca57340ad8ccf1bea15e46bb881d104e02cc9704031806e07d41dc81f5024200c4019821d1c2200dc7d3807b049e4e7402e90f103ca038411d82cd0dd61bb416d845f0d0a0d840fd8ad115b22b5cac0851d0a7a346c40441fb838a06ec6418c97191a13142e38cb083eb0484018803300f600dc7d381e527221a14a878ab6824300c401b8fa700f6093c02b81e509ca0b5426e82db09d60f1c7e3955901264e4466f8073156e4f5c145872b18762f6c08f8a3c8063384401b8fa700ae079427284dd09d600c41e3824d01264e4466f807327ae30ec6f680638922358a018c033006e3e9c03d824f047643c42ce834703ca1bc427782e109ca13740ba803100c653fca408fa51946364c40b8e1e80c7325c6f083c503f500c601b81210066384401b8fa700f64e7487885a10476079422f868526a2018c1e28d2f194635542628e1f0b7e171c70b8d9303721e9c01882611061018e019803721e2079455b8e210b7a540a019ce11006e3e9c03d824f21e207940318c91006636c4a7f85b90b7a0f140fd8dbb225a4e4422f872480c7384401b8fa700f6093c87885a100ae07941e3955901264e446d3807308be4d446a34033806e3e9c03d824f0b3a07940ba8c910066369ca4083b91afe4e440de8685156d00ce03d939d006e3e9c1278d21192200cc708859d068e079437886ef00c607d46dd882d0e4a1f443e7845f0e8220849cc8417011a10046bf917720d635dc6db41f580f64e7401b8fa7049e) (ReplayFast.packedGroup 6 0x35e40238cb5037e0b3416d858d0b1e55cc718917904862a0a003cdbf006235e40238cb5037e13942758007010601fc6f68d6300b638cc25c8269092e2a5a02dc0831bda32d40188d790de21bbc37685c7080a1b242f18c991c41001e004805b003e36fc37884ef05c2139426e8d9f000e38cc03c8ded010223147d28d631c22178c372859904ca388463e8dd880f3001c7198d9f1b7e00c46bc8047196a06fc37886ed0b6a0d7c3c28d5b26e207fc6b180791a26080c8948e2e86bf36fc0188d79008e32d4126c73f1b023842003cd9f00b636fc0188d79008e32d40df85b30f0a1f3c003808106be37b2003cdbf006235e40238cb5037e367c02d85b30f0a1f3c3c1875704ce358c1af8ded00fa344c126848b01a2001a1afccb5105a3842126cd631b3e016c0188d79006a05b416f82d500fa344c0748dff0c9638bc10d820311ea27d45af811901921c9a106c6ef0dda54220adc00902ee1bc4377839d072238846ec85bd0b1e15d209cc5bf0dde1bb492086d109160df41ce803b1c41011e0ad8d9f082a36fc16a82db008e01c40398d131b1e358a023c415027236fc0188d7905be1bbc16686eb05b64144023809282b7105409c8dbf006235e416f86ef059a1bac16d8e7700ea1184023cce526b600bc0238dd91a7a09542c4820d048202c43bd8a8d016629b49268a8506be07f40ad861f08be093434a91e8882b04e46df80311af20b7c27782cd09ba0b6c0a39511036634f412a8d9f048239dc03a864f19ca4d6c71481fd082a571c6ec41e18aae1b1a09ccdbf00621ad436795111c4204e471985a50e4904e60048dff0de21bbc09c8d9f02ee39dc67685c70aea33940f08e2f0b2a168c6bd8dd8827300c46bc857f0b52175c40e881b0eee486c7ba84c91a7a04e46b14725806235e42bf85d7103a1ddc7ba81431a791b3e00486b51b7e00c46bc86f10dde0b3426e86eb05b613ac3678d9f036622dc3708e330b7215d42c695730b1e38c423f93808dc30b5416d8699051a2a42367ce770c9e078235acdff0d6a37641d18e108d6b37fc35a804b1c220e5c8718dec8d6b38841d78e10828f00c46bc81471b7e06fc0d98cb51b3e011c2304147806235e40a38cb5038606d47108d9f25ba344c32980e91bfd07867148dff006235e416f84ef059a13742098ce503fa0fb40f08b1c866b10ec19a46a5861a0bac27e866ba806055a32bc2d7059209520f3c17f03cd0fbe32b83ef1e7a0fa479443ef87da0fbc8c44657a38a3d241f591928c8f14d490193388c870b9c9f745ff85d613f421d87a88bc3125c71945d58a5e1c3a2c2c2eb0b09174e19187148b9f14741ac45cda9da06d40e1914280570c6431780d30fc1006639786f880130064004802a8b230c345304573a84a508a2b7d23502c515ae186812884730a6417394cb1c39076e0ed82388acb13f41758e8283f70abc0fd455d8fb2202a0c7c77d065d009e1858330803310ec0d480190446088443888770043034c41140198a36009c01080db0aca157400c82230442063c052856f115e15ac456456f8442088c068856f01e633d43a38317246250cc469456f810a15bc7ca833b0ca6322a2b7c1b5037a43ac3298f868ad74ce4262c76b08e748c4a19441d836e3f721aad2071b09073e01881ce84a70c0c30b870082b30c0c9e8402b936200ac26240c19f5a1fac239402b86aa0bc4060823b0056094c0aa92310f6605644a4841d0ad60a7c465456b82b20cac4a4441d861a226a1a6c7b31a090d1e0e480d7272d094e1a3834d0a0a14044be9273132900ae0158019068e0d34089867d2a6905662b589b70442240420e891905e2030411195a7119623a44be8253016214140ac456b8de60d5220ec23b098907ee11783230bfd0306060841d03f626da20ec0ff083a265408384c488c7125c854441d868e0d3420bc51109011046a4487dd0eb9103e067831719e90ff614e8c76876f0c8ca7d4359888214f21a4c1150a81062e3428e008013062c1db85e7001214341fe400983160edc2f38009137e062c1a4834708960f3c1db85e70aba15bc327925f0dfe050c18083590d250ff600489be87b714341ecc52f0a8d0ede1db818b8182062c4b793df1112236c010802701b63b4c06883c581623b721dcc52d095d0ede1a4834708960f321bdc6950dc906b629684b0818306b40604359868e0d349754355801226da1a9c50d069714b42a3433daaee0e7c1da83ab230108761c8839d1d3d07961d48ea6801307ec00481e506920cf410e8e0d072237aa19ec1e5069238441c88dec843b0d241a58347069a0ff42a2854309e507961a48347043a10bc1fe400983f600240d6c01900421d2a004c00903f60d241a381ad03ca07d474c83971d3507d61d183911d450796757834903ca0e3c75241e5868e3a720d6c00903f60d241a381f5035a20240f2853f074e0e6c8bf41e5875607920d6c1fb068e48c490781ad1976520c05485fb0822022c45e41f583f6022c46541ad83f60d1c1a9859103ca4622004c1f5001206b44ca82f90056008400c8347004e050c1e2848512f2199ca3641f583f603061a48347018106b6004842f068e06b40fa88092462483ca8d8cbb243e520c07f80a90cce17ec72988c1085e00240d681f5101248c465d920f2906546c1a3921f1b92160401c83e503f60e341a480210032)) (q (ReplayFast.packedGroup 6 0x367c03790712582122c03c80871c65017e00380351bda011c710805b1c22051c69e80311af201746ec85890722359c3de8f9300c632d423484eb09ba1204961805f264a358c2f08c3280c70a5c0188d79036a20b46cf8e33013e4e2202ec009006a37b40238e2100b6001c2c782631c6616c40a38d3d006235e437886ef09ca13ac70884af091e018c02e89630f9a15d43ab85bd1b3e06d40378cb50282358c13692de80c738440238e21006a37b41cb806280b7011c71080351bda001c27284eb00b6019c36b8079095e3844046839f258d019e0238e21006a001c27284eb00ce0834886808680cf00d427284eb095e019a046cd631c660b5416d815b1b3e0a541368a9680cf2b3c0238e21006a37b42458067010f1bbc376807f8b721b1a02dc0471c4200d46f6800700b62adc03cc6d700cf38cc2478e1080c7194c6ff405b808e388401a8ded000e2acc02d8e2f0b5a01743e8878700be367c037819d0dda18bc55d405f89ca13ac96184b080bb41c41be8d9f00da4b0c6b1405b80122acc0238e21006a37b400380311af21bc437784e50dd613ac2db88b715721b642ba8e310aee163c6ec805b0f9641c46cf92c30972178c9c4405b808649743bb805d0cda0612023c0351bda13942758e11073a011c71984af091e2acc2e58047006a37b47088e33091e0e7427584e5095e30ec36d866700b638bc3768c3f0e0e1bac61e8007006235e40a381b7038634f46cf8cb51cee33940a88f6706762fe2023c007006235e402381b70386367c9928cb4808f00d46f68e11073a001c376805f2712367c02386cb04c209fc03192f6808f00d46f68e11073a169c245804720e1017e1ce85a7006235e42bf86d50bae38c440e881b0eee3e4c48891311a7a04ec6b1405b806a37b4708839d0b4e001c0188d790dde139437684eb00b6367c2e1805f107e09f499286d50da232d4718848b0386518c95a880c80bf002437786f1006a37b4708805b1b3e41ac2e18177073a172c27284eb1c6612bc2478c3b0db63e3c2cc8c331bb211a469e81471565016e1ce80311af215fc0db806f00b638cca2e92b52581016e03780311af206dc1ce85a70afe3cec0cf881b04c23e4c09c4047806235e43e788211f0500d60188d79006a016c71081b7008d016e01a81471a7a001c0188d79059a137416d84eb0b761b64718825d048e016c6ec848708da243c97385e31779016e0048d3d006235e4718824705b60b3412e86f10dde1374275858f0aea3844241846b121d00d6708805b1c66139416a82db09d600d46ec805f1ac612cc249884b1b3e0a541368bd707520eac71093411969017e01a805b1c66017c9bf8e2080bf376400385a5266604ec69e403580b6017c2e485bb1c42019c01a83b5027a32d201ac05b00be17242dd80671b3e00d403c8cb480cf38cc7108d9f09ca0b5416d84eb1ac612cc14a849304da2fac94081210db5017e02d8e33006235e427284eb00be38842bf806728ba206c90d807f1ac612cc955884b1b3d01fe02d805f00ce001c03c8cb5006a021c6cf4035806235e47198e210afe517401a88210e7e4b6a03cc141000d019e02d8e3300be38842d2800709ca13ac1da83af196a37fc03b932728b6097c1c48e2f1c52344c259924724b6206c6cf921b0406019c0ce405f8de21bbc2c784052449016e00382970dde1bb42e2930b1ac6016c710809f271208343638d9f091601ac02f92d104c2384400380311af237642c492e9028a34f202fc05b1c4238442e2932d0de21bbc03b8405196a163c1d58dd880b7171402d932b1969016e708930b1ac600c46bc8035076a070c02f808d0e7e20842bf8f3b008f49d46cf4007806235e46df8047196a06fc003805b00f238842bf807f034637b49858e111ac60ed402f80e1112a1cfc6cf88210362175c2d182131c5d068e0188c991af101fe0188d7900f238840238cb500fe49d464c8dec80ff01e4719807f0dba38846df80311af2011c65a81bf1b3e37743708781075a1ddc6ec8f7502434d1469e407f80f2388402d8047196a00c46bc8c991bda4bd46df80311af232d40df8c9b1b3d01e66df80311af2011c65a81bf059a0b6c70880791c6601fc71882570dbe090c32c8bb31236205c090839f1b3e37646f6858f290101fe00480791c66011c65a8dbf1c2200c46bc81bf006a1bc4377858d00fe15d497385bd1bda51446cf407f80f238cc0238cb51b7e384402d80311af205dc6cf8267102e249c12083ab1a7a4d146ec40798012016c6df80311af21bc437782cd05b616e410685e30da600ec2ba8e3104ae090c485405b808e32d403f8e2100f205dc02d8ded290200c46bc8dbf006a06fc13093ab1c6216646ec83ad1096122c16a86eb0dda0b6c0988d63051e038435b873d1c22312462383ff250a0a9426384fb2add01fe03c817700b637b4a408dbf006235e40238cb5037e00d42c6858f1c6237649bd877b249a353c708405b801201e40bb86f10dde01fc71085bd00b615d203fc0311af2011c64c8cb480f309846df80311af2011c65a81bf05aa0b6c6cf828d05164c2c03f40079b7e00c46bc8047196a06fc16a82db000e098403c8d9f0516020403fcded258a09343c24079800e36fc0188d79008e32d40df86f10dde1bb404181a7034637b4202805b1c420e8455d8a7b0c8e273a02dcdbf0062) (q (ReplayFast.packedGroup 6 0x21e442f887d0a0e08a41848849065622443d887b30f6a1eac91887492a3632ec6e49521020a040405480ab11161c1444292250872399c393886b011603cc2e180d30bda07323ffc0bf0fc209ec1768297293d1fd6284845324221b54259427b8fc202fc14b827b123a0abc17388a3125e0c341958b150f611f8613d87e102ce253a3f0c0bf052e059c48482f3055e051444088b5124608a4189884912760344294928f29921dac49b9231197602a43828df1126502fe05f813702ce03fc3f0827b0ffe1fd413d80bf01fe059c09b87e10ffe05d440a880b2a36229c91884610f6621f440bc2990665205618694952b9e1eca3ffc17702f6253c440951b0eba481c9478acd060e0a2c49140bf82ce1f8413d80bf129e1fd6451830d295a52523f5d20f24620bcc3ff40bf8fc20bcc3f58881017e254c18d87f5101b135c2718543251e53243b58937246232ec6e480a911b2186420947f59a0e532449b40bf9102005c0ba80250a5e507468388f7298602fc49b80cf01663b3476482411da11fae3f0817510161fd418687ea8feb229c2978461283a1fd4184830b11e5202e179819b0f6648c490787ff8f46484a3fac2f30a5e11843fa92310f660cac14c887c8feb5484683888a8fd71f843e994c52a420bcca9688ba8fa7142c683844909c61f4c20980a9298a32ea3e9c5070fa51f8613d891d02ce2424a5888788fa717ec2e147cb9a3e247a3c1c30d061e229a3a7c22910910fd6222854684f71d3c13d81670f861e0c44082f107ea0abc43e830906561ecc91894bb0f950fd63a7878302ce22043e1827b07ea1f2e3d3888a87eb005c01480b3297614141eb84350ec61f641fa85fb009a224408981071dc91f0e00b8025017a18847bf47838e9e09ec3e187828f930c34a5647c3861a0b9c9d947a78a1a341c224861527d51e0e0b382f10f060abc4918313159a53243b58937246256a43be4783802e007c01280db01a21e0c31080bf126e02cc7684783802e009405e88d901623b4229bc9610a6e437213dc74f04f6059c440829f10d509ee3a787a702ce09ec23094210f0652cc3e4478387b611840b382970ed648c43c1804d0c9a08f213dc7a70e9e4f7c0b3817702f21f0c3e5852b06361f4c46c892305e202c413d875d240e21447468e5519fa09a4063944911ed1f4e3e582e70532235c058933d04f70a5c00b878302a603fc13d47cb92a60a6449847c585360a7c49147c3802e059c14b850d02ee05ec145828d022a04dc09e827b0f861b4c32786fe8f870a5c0bb81751d2a22d446888ab117e0c3429592c919f11e9e3a782c50f8a0c1c0b387a7298a1df23d3c74f05ce0b143e283070f4e500c3e147c9aad2248a3e1c78308c20c847d6899f19fa23f23d3c76b240e48c43d894950ef91e0e3be82991f5a24a23becfad1275122609884888e9f1d3c4878167121221e418694c519f252ec3be47818a4a05dc0bd8e1d02c252ac483474f8e9e0a5c0bb801702f61f1413d82c505ca0c0c07f88d5026e21e40fc828b0162244c483953f02a51dfe33e92108e9f21e40b38909061a0bac3a788d50c423f0c486477d91aa1884486427b8a1a013433e84850dca120c13d95be8e9f21e418694ad1a091d2e29894be8e83159c0bb857102f60a2c14883230d8d1cfe12087f51ee91cf673c83328e770b1414546ad816223aa353c6ad0d4e056c0264271853209c2397c6050e5e1c5426b84e324be0b242fc472f858a0b4492f84db0bf1083e0d8820e8e571afc2d8424985320922318c63b0c611a2e345936883eb0cf4acc81f50e4b087474c47178036004405f470783161a74a6c47058a120d8493484e909011b8608895b08d9f08bc15382588d731b9c27f87428d6b0c349d08d8488231044655442b8a4210e41bc842a8d130c3417591fe8c7b12fc221853e82bb04540ae46118b1a498a304d38b0bdf1da419a446d88da1c4a2f0c6bf0d7203822ebc51f1b09170e176939e8b7f0baca6e85848b6f48c49078d528b6703fcae745b18a621c3a0fcc50d0a5a151c026867d2b624f1c9eb805503f116b6918920f2a3648a437b45a586021c0a2bfc52f0a1a1c4c23687148aeb568499c40c18a02041c06044ef8122023c01644b98e06135c26f87132476069a243c57d00c206f498e911d1e7511d62b082a9045e158c2ab819c88db16fc92f85ef024111863588d0c80fb01f493d44158bde1704070440781da47d40ab44058bce1b6a1ffc7c5009a0b1c16284750e2218dc0ad42818d620a021c4c2ed2acd0d7e27b853a85c3210c42692070e6a058c152d51b19d632ea0afc0d107ae10d40af42958a3e39fc29c4009801254f213fc0091f1d095e00494e2849b00245a3420d801218f2101c009268506c6004926e834f002420341a3801234520cfc0090c1106760048dae830f00246cc4185801236820adc009287105460048610828f002434441418012430209dc00914e104e600487048243002438b40e1801215d2016c00900590236912856107c5021e29886af0e1d006627d851d003101e6025836e80d3199cab740678b524a22031c4e50dda13ac462818680bf1bbc26e86eb09d61a3c348859909010176a4e806880b716a47c4404790a214d201ac5072b29001e0188d79000e00d46f680471c42016c0a38d3d00ba37642c48e110722359c3de8f9300be) (ReplayFast.packedGroup 6 0x1f0c47887830f4e1ffa1aac45d254507d60bb817519162332014c50d24be1944327871d03be159c00b801f00520094062956b06aa0524a30922503ea25a21aac56702ee005c00f802902f605d4012825502865184645922503ea22da1a4d4c129750b86434928e82531ec40944201861a490a0efce75017d05ae74381b71d4d0466157931e822f04744d94105855e1222080c10108be047448a891d1236077c08288071012481c918920f23e220ac07f866705c2244c28c886502d621e418681630a82019408c82a4820b077c22f8117020a199c100882a822f05dc07f91f1055e1d742448879240e2144489830d0a821e04669849306461f2a082c1df0dce13f4175810502ae1d743b39207109e0b84a4189130a32334c29e84bf121636d443c890d0a820f9c246878e820b077c17581050eba1d9c903884f022e0b8622992110d6e21e426b8349096504160ef845f05d608040829482840321940bb816b1086481c157848910f2244c186851f02c61504032811905c1077e27e82eb120e0c247b383310b86574433387b30f6e03fc918920f0f5e32ec082c105022f244c27e851919a612fc29e890b0a0636d4486410589fa354c287890d10f20fb4aa7410186aa157c2b8869505d605dc3568101133a24747d692310f662024a0c89a90d1a0cbc14b8299091224ba080c101121e21e4175830d0a3e37f419841018052005c089885d020a24a41578100820b2174448830d0dce13f4175817702ea0a6463b8229106612dcaca87b10f66045c918920f23e2481408281df2189040642e88bf053e1b84080936123e1040614f885d0dce0bac0ba810502021d7c867823f06661ec43d99231241e32eca4181dfa40e219c0b58891061a147c41981630f5601ac100809703be1c823afc29f048e488441546e182ee05d485a8fab220d1ab608e89b3122a21744c8468d861a228a315c667103109eea078546823b04742b385710c5609ec14b87d3054e207434686e10cce1ab436482eb191e21243af46ad8a5a54a2346c11d04f618ac3e982a7103a0a5c175855f0ae21a34356899d0a0e0cbc3d9923102aa03fc2d9876511bd1ab62af862b0ae21a3408e827b0fa60bac2808297054e207419787b32462055407f85b30d5a56523afc2eb26261d7a3e9c55f0ae21a3c4188355937a246c42e899684f718ac08e8355137a1f4c283855f0ae21a3c17583311ece1ecc13d923110350d5631589bd02ee047431587e1058a55d440e81750a0e0bac19883551ecd18ae0bb811d017e0acc24481750a5a159c00f817b1a0e3dfc43b862b0d5e508437182c50bce09549128137096918ae40e817510e2218c315892f053a217a431c931053a218a438c8d102ea21c243bc17702f205ec0ba82ff04aa07f40a1864f0dc6322c35788d110e318ac467486b8ca207f2417c3b72a46055a1dbc0b10166237208ec3b7023a20fc417886910d64a3c439486ba672227a434c2eb274120be186830b10e51f4e186889e8b6705ec0ba92fe876f047429783b7017e00a400f89c5026a0acc40e82eb0b66052c07f949a8b67141c0ba81432a9a096a1dbc3b7017e26f21dbc9a9023a05dc451830d0a4a16cc3af875d240e38740b0892f022a0edc417475fa976260a2d9c84902391556320865486ab199c3d985b304b504761aa8297023a0bac0bb817b0aaa1d7c4d688690f06229c29287d3130e32ac3ae920728e60584a95890490d324c414e88d08ebf04741aa8555052e02fc0ba862b8c56199cae9825a8c57141cab7455582ea02fca6c829705d605dc0bd89a913862674291830f0a021144451875f0aaa18ac16282ff051623bc08a81610ed648c4a13462b861e1ba405f82eb02f605d412a80ff02aa1d7490388510f1e058c211870c8aab270c4d4927d125d0d5608e80bf056605ec0ba878306aa15544d688a70a4a21a4315811502c256b43b580ff2462095417f8dc911e121a60ba80bf05660d542aa89ad114e14943c1817b1262047c43195ad05fe542a315c175017e0acc2aa817702f6545c89282c5120a095407f951b0eba481ca3943558f0602fc17589a91386228c291862b022a0d5408f892e86ab05d4a6c899d0a020acc0bb817b2a2e4494162890304aa03fc0aa83550eb91d7e291817702f605d434c86a1125e0a441468115058a058412a876b01fe1d7a2aac30f05d6141c2aa4863938624c44788861861239246e4485f91de348c4c14555991e31942df411d8ace15c4363885f13820c3c4d3852310c2148c4de850710d20c3c175816b113e512c31584b7191e16fcaca87b1022a04742c0920710a220bc0b18d1f2816246c04b869f0d3617ac2aa4861937a05dc0bd829705220a3408a82c50fc2227c48d922302c11f860bd81750fc1217e4e089bd134e24b4350911a909314bc683483f8a5e507241bc29905da44cc37b48338a3e18aa418c1452b6120be0bb817b02ea0a9ca8b82c50fc120b64278737033520ae27d94e6903f144ca2f481d861a0c2443e481baa36206607f95b0902b0b9c17488d490173fb4854824720b111ce23987b28fff348c4c347f5888e4aba3f0c2550222511a13dc9bd04f6246a382c3a5249509ee3368996839b05dc0ba90eb1e223c6c77b8ee904823202079c52d0fe902fe05f8145055e04fc0a487e104f60bb437382970ace05dc0b5801f0ffe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c270831b02ce1df4470893d0eff4824947477d86c230747aa81432b2250d239ec3f50e7a14344b8897f0cfa1f0c268473d81a214ac3748e550ed614142ff46b986820d0c21a84268d1b034421387e30ee63952330d38307e10fd633083890d1a13fc37383450686059c35c89550a5e14a43c7875d2a4224e428583f48d730d141a1831b0a561ae49e5468d8d1a142439e844b0a8e14bc3bcc16712a91cf618d852b0dce1bf61a283430a0e4d5494746c38d8612d2330c5290cc115ae3d8856a8d5b0d141a184d50ee61d9c0b180e702ad0e26283834506861b9c29484d50e6e0e22353d3bb0f591a360b3893c8cc3059c4a882eb1ee11336180867f29a90efe8ba8ec10372450a015c3bf099a00aa31dc7ef0399182e18894008bff0d0c1a287428833143c20c921f01fe2134a7e90e68bdb182c07045e18bce111c1ea45cfab0e545a2e6cbc118c619b463a4401880255721dfc319087618bc1df45b389f2173a236c31f05fa144c236457f8926123c83b4573813a2ec22b8c1d5014d15b6029935c8acf0b3c91e455fa0ee41fc2479078802f005c3c143ff802e0ffa236c01708d9150600b854089df005c353420f802e083a23ac01709dd105600b841488e7005c2f0445d802e15fa20ec01708e900ce00b8032878b005c3304009802e002213fc01704fd095e00b8256849b005c126420d802e08320d8c01703610d1e00b86ac834f005c0d341a3802e068a0cfc017033d067600b819c830f005c0c34185802e06120adc01702b5054600b8150828f005c0a3423f802e201209dc017027504e600b81388243005c09040e1802e0382016c017005907f616386fd0cc907d63bf84e9183905ee317834682f311ac01f877882ef14b4938417586021a4a08ed4bd19dd045e14f8d2281b702dc9ff8d648053508c2b991d5075a3ad2012c803221243440da8e96803f1734a7690c5037a43e200bc0db003e009400b821f00520474283811703360c3c3db87650f5e2054472411782f626e2080c52d1a0d036e00b8221003e254c10f88d9004a37243ae92072716220200fc01f002d009600b8101003f05e40bb863b064a086c00f802501b5040601489c3002e0884014894f022e005c1108029129e0c3c10f88ef08e6298205fc0d10a521cf200bc1f5044602fc45a88f70052253c00b856d0ace157c2b881752a76220418b80cf0202065c491832302d20be440687151f1a192420e410182ee3e8205fc1f5044600a408e8168802f07d41118029002e254c48289c319de1edc3d7811d102a26e200bc1f50446040447b82230052253c00b82f90a0e05e40ba89371efe32ac0599231294a20242fd85cf03fa251417f80bf1295005e1118029129e0be445a8567002e007c0ba86190a6a2154918920f1976546c90f80a901fe199c2d989090efa1a34287930d0b6e024c4999225127e022c1bc8e7a820300a422e8101023a26cc28e85fe8203066c3d9920f24621ec442882ed005207d422e86e903ba490c65d951b243e520c05580ff0cce16042d98101047e1eac2f68603104a14d43c54047808e1ec219cc5090896151a0fac5710abe15b42b3953b078a0cdc19c81f51a22344c91d43c5805215c42af856d0ace54ec00b802502d202f408e888111b223dc06783c4902b13ec19a47ffa40e175a3fad2f52b19012603a80490b36073a3f0c0f700ca1c623e9c23528251de607b87788f9701c47c247c589c613847aa94db18391f0e2a3814524f11e0e288867d009a183c30287030db60b1c2ee910b01c100ee36f803b0dc9162e2c6858b0dfd1d4629887508f031a1426887068d4f49ac15786b10c6618dc13f86de87ff1a9c33e83fe849b0aa41264021887600823bfc50f0fe908761cf821c8ebf0e8c87447518262529a3a0c031149d0d2e284834a8e4314443bf4631864a18c2370c509278d0b462c68f2284070b4410146c78c1a47ba0ccc16f033109ae188826a8d5b1baca63419d86420672346c2f124090936190824c8c2f1484a3e41e9863207a22b2c2af2925080e16f82028a8314c42f087128a0708dc332446d88da1d4225bc31f2841063e0c7853a891308d4095912488370c3c25b43e7845220f21dbc2eb061a147c2b2833101ce482a0fac0d301a221ca014c029060605e40ba86170f8607f2014c017004a02f401441df828a12020bdd42f11e100a601495a70dd605ec01482fd066e48ec26f94110ca20884a618cb6805300a40b441cd85e232aa0bdc149010a00a40a181df076e05ec46388bb116213f41788441105d05ee0a4814303be04f4375817b05fa0cdc071923a82f705dc00b817b02ea089489281f51e1a3c040db8f1d0ca6438c32481cd1e32106c79041f58f8a242414e890683bf05ec0ba92f88053059c01481df129500a60fa87c306661ecc918802905d632ac3d388ba805307d41998177002e007c0ba8029221243440da81b71d2e45d409e81430126438c8409023071a457c07b91710f9216d441c402983be1f0c9ef81f50652089441f83330f6648c43d8817702f200a440a82b707ce1e9c190941b1956222a0fac1df03ea00a424441f5852e05dc0bd81f5058a0a34281828a83eb077c286925f0c9e19441a58741027a07d2014c3010051140e0ef85670ae204c4363852f0e2a192c1ed4489925a0a6448d445d861e0c2c48243e7a7be) (ReplayFast.packedGroup 6 0xe2604486a7018213f41a28343112e1464707934a8113001435388a50e52030404484b729e61982044c6a71141001606084fd068a0d0c3738005001b146c9a540058e521a9c00284b71141001600286a7112d001617c86e7018213f42a9800d000a0d142a583430a3212ec25f838909aa1e342ff80ff0ece21344048cbb243e1be429e80a90cce10bc1f6873d056a1b9436f809f048a0424337808910691cf64cc897f253a25aa394c6a70d8e22a2389c7d70f591a1e29882c505961c54a2085408beb14c422985110dd61bfc92f8687058a0b2c2a085f50e291bf62cc836c87eb53cc1fa81688d4f030427e843b0d4d1bb62ee815a8d8f030427e8345068650fc40483348d0b144409d86fe8c6309fc36e85e326b20382266c6b1138a138425c927724d618dc319815b27a6038225cc23728d50c963918cdb0cfe0acc0ad86b30dbd07ee3758a6519b60c0433f84d909ae183c30284b9034e0b3c332870f0c6e056a0c5c0c11f5a041c3b087e90c6104a6159818b29b21a142ce86df09a2069c38386330d8e351206dc6b30d520382060c3f5135e03044bd81fb0a02141c4c995a9136903061fa8325128e036c1a18345018226ec37485050f1e0c3c0944389868a0d0c3c5432587ea07ec28389b50a0a569c4bd41fb87ea0d0c1a280c113761ba406d84d50ee64e2c44c40db87ea030429389ba81830fd4192899301b6269406084bd135e259444c809d122e179caa08281125503061fa809d07ea030449583251326036c4d289172a822262060c3f5135e0e244da81fb128e0bf41928993068a1334a6a80c1122d07ee1fa89af07ea226418680db134a14941928993071226d4376892b099a245c7d6875d2462481c3d98161267207ec47f46ed8dda0fd41c489b501b6269444c83251326550448b867f05661b7a376c3f501b6269444c8525068a0d0434c86b10dfa24aa192c3f5071226d41ff89ae81b71ca429883f50e260b1418f8325128e23fc37683f5071226d4381851312f61c041fa8389136a17ec06d825311cd1bb61fa86ed13261ca42988713063e251c6c4892b071226d43338249122e19fc4d746ed87ea1ca4298871305a60b142d88389136a1bb422985110e06497c27986870cee1054977472f8be2497a395c6330e5d1ca61fa86af135d0e261fa889907ea1ca41c4894683f70c9408a830d07ea50844d2811f125607ec48b864311911ca628386e707ea0d141a189af096e269444c85250e861dac70e933912564ff447f41d383a6074495146fd823e3874394849e8bc30d842f046938b261a4a330c8970976224a318c33f068a13dc238445d8c6e1caa160c6af0a6218c443a42bd8c6e021a0c7c345068614ec0c78807057a1e3a0c7c3450686063c160934a88630f248d6440d87ea10cc44c43f582ce103444183f50a021cf435343f5881a059c441840d02ce10c44aa83f5126a10e422e883f11f110c60b3840d129a24f42068661081a220c21895a912a110c618d8431081a250429186e90df91eb619f8343016614141f8473d881a0fd421c893488bb0c5c22e443182ce103440289550862220c3d6893d0a021a9e1a2834106861cf4068852905821a9a3d6c7510f5a2492218c167081a20144aa8431109224e2218c167081a0fd42188934900b059c20681010cc324e4374840d07ea24d4441843f0a56141419f8345068602cc33047ad86261cf23c5d51b0a0e435a315d20f2462546c315921e8f07564493d477d8a5a4aca356c671030d161e028921c881b0fd43d6840d101a25aa206c3f50b0e142c22488491a0e138c28b86ad0c2a56a49f8840d0f4d1ab61fa8783061a1df4402896d18960bb4356477d861a1e2c21c877c8f170c34176878b0dce1ab628386ac8f070fd41a08887112e10e48d591cd279a4ed43c1458787ea161c4ac888d08721e2a3d6c5870a5a206c40c8d07111a261428687ad0a8d206e296858707ea341c4ac888d13120c34a0e88fb0872117240cc5870a5a341c283830f05da1b9c446852b0d5a1e2a406c43910191036abe840c901b1e2c45048058f16221a401c38324f6155c00883708fdf0dc4370468d87064f3434647e38a12151c270867d009a570478f84828f07476424990a08efb1cf4452425f8b8a097a3bcc36f06da00449b5473d81a21cf224cc69909311a3631b85d488bb035c39e441985a60b2c22e43f5889610641fa83450686229428683db11521ba4346888d0a8e188427084e30a2e14b4437877d0f06224a346c5870d19030633380c088331b9c34683f50832141c3bc830f0eca1f8c921888c8fc7179c346830f07ea0d141a18d070a2e1d0c437885527ee51523bcc7790d1a1f8c2c389888fc71a341fa888d297620fc91894e910e9161e21a85868ef3142c1ec83f511511ae611782a71ae510661fa88a0849f0d8420c86671c2a57142fd824f1ea91a360b3888307eb112c1fa868d0d720f6c3bc46b987ea1ae41ed87ad885e1e2e068830d0e79161e19f8343297614142c3473d86820d0c294873c8d730c34294878b0d1a0fd4068928f0ed61dbc91887330d722624683871d0c2a1e9c271830127f602a449093c313411e2e1a08343085e14a4068873da4fe4a3a346c52b06820d0c39e842f0d191e0e28090d719f11cf639e852b06361ba4947876b0a0217fa39ec3f50e7a188428685470a5a)) (q (ReplayFast.packedGroup 6 0x382432c45910c91f4e93a93bf052104ce09987d290cb1af4281486381a2034c503485990b21b9242fc223035121661e683bf07a520f641e846708d2050c81e483da31a050c2359026877f012cac941c5877e071474b81bd22111836875860d038206cc897460da2c606dc87f40bb8c1a02ea41dc76b240e20e6918920f100e36f21bdd2a706f520d6395847301c218dc2d8474b84fe1d2a419c3d701ae3282418c2f910aa377c42d468b8a221a2a1a8cbcd17960d445e4482f81a2034c4fb4825879a012c1e940bb85fe02ea40ec1111841206e2e285b907a5206623985b08e971abc36d85e70e951cbe187830914490d1e3978346902328ac7d68a088aa7154c533474b88a614c4357874b0b6212bc0979326901b14440ac4805a44a50140a547ff97ee3eb45d247fd816630223fdc4410d8d16ae3b592070f6216aa3a7c2990e9d1fa696a814a8fcf04fc37147e18a3e55223d6cf431d6603947e645538aa6294a3d1c0d114091e3e5d58c230cda30423c6c6330bf11e2e978927502091dfe26c936c8c3f17e4070460d8c3e183407047739e9a3f640728eba838b07141df4769814e0aec1f080da862b0c3c18c83148e731164259447f9f4e4dbc23f466588b21992096c12f02591a8e1f185690ac21b222aec4530a1e337a2a9c66d142504b6096802c87eb0c4c1a2c2f1299102d6237816927be02d430a84490e3a0c041a2855d0f4e2124ada80a906c21ce41fa855318e61a8c52d43f587ea2bd459a876b24624f0a39ccb13145a303c60d8e85271515762378169016a185422495b50f4e01449ef959124f60d1404988b318750d1628686150dfe11249ef93f12b5219c43d395b500a20dcc2f38655030e089205ac73908de05a49ef8713068a154c05a855d24861dfc5224345980a28b41a28c1a8e7311bc0b483db0a1a192c328920124bd1576595834513d102d66298a5f168a02d421a94d087e713e426083510a7215741f9466b85d619aa351c6a314c1078e3c982e7061607240f194de8e3303dc38c42e985d2489a38cc127001f1d5c00746898b8e1b422e5c6891a3d16ae17687a3289514fe2c0854888df11bc0c7840d881a31bca178b42881b1034237c167031e30640c794cf14b91036111840c88db0bc40ab440d831e31bc60c826914b90ede28f833f85d61ad20c7c18f02ce0cfa1a0c5fb29510cfe0c7833f107e0d041db82ed0a0e154c2e183310bf61ecc9188cbb0152341c22494a2876f0bb428385532486170c7b3833118a629144ba85810f621ecc2958689240e48c468f870b02c6058465d951b0cb216ac2f580cd019202bc29f4341983628b418d928f0ed648c46e4821f16250cfe0c78719081a0cfc1a087b1240e214439483b70b9614d44ff440d85da1034424846f299a11b2237c46f17011c6638c8c1b16d2191c5164719831e21245b4866f1809063e0b48329031d0cfe187833e8a931524970418fa53e063a29fc0f7093614fa1acc71906b109ae19a87691599063e39c826b031e31b239ec1c929be1e6c305418f84462e4c27d818f08761cf2135c6e70ee602745c88bbf05e629640678223167e07246e4875d240e09ac6c28cfd17d2145c4e28c708ee7088c0c7877315c61aeca168667088656bc5bb477389f61dcc221873c831f147c0c7477385f213ec3b985d70ed648c490794330dee2c7c33395ae8ee728e44f487618d8256ba39ec53d285a201c3ff89e88e732da460b8a2d0bae481c40388148bdf17bc2eb472981a251da0e2c1c51ba51c9e17c94c88e33202491895208e2702cc0588b2a8d8f147c39c85d68d4f0a5c3714345886a03441a246a5861a0bb419886a3a7461ec2337c0d3086a1986059835e87eb0fd44f445cba51e297a0e3c5cb038d18be2938b9c8bff03f40164553861e0c3452f454f8c0615264148548800b00143f042a5800a0a920ccc0050331003e002800e8a97001438c4549800a1fea29fc0050ff9126e002872688f3001423c446fa99227fa236c11d1489104622583d8881b0c3418589fe87eb4e2c5a243b79caa4ce45cb43898a520344208435fa3ee32ea1a2d2351ca90d0e1e685c525c90d06677819b172d0cfe1858b96805710ec01542c189f614f49d1880684d30edc352418f93fe00844f4418b8a3a10cc1eb933901ae18bc42c40c1886618bcac14099a97a0cc2044c30d24124ce2006c6671081002e27e8358800b1a9c06084fd068a0d0c005800d112e198428c88a1000a1ec43c786e707ea2292002c6a7000a220c175808910fe31dc14e886c81131a9c060800b001a228433086c709de22a2006c6a71142003436386a71152001444182eb004e0b02006c6c70d4e22a406084fd068a0d0c3db87370f5e146c1ac84d5111a1b9c452871d058a5084450400b8d4e030427e83450686002c44b8089114a1b9c006400b8d4e001444186c7018213f42a9800b068a153c1a0851919a6063c40388090fda48c424d954323e209a404c875910761a8a044c0c109fa02242a486a7000a220c0608809246247c407f8721114102263538893031621ec18080c10112146c1af40898d4e001444186c71152362443f8309031621ec17580c109fa0cfc1a28809102248c43f3873723e211bc19780ff0cce0a5c4508259059e5082002c6a701821ca400288a501120e24298846d111a103429f87131011) (ReplayFast.packedGroup 6 0x304524830b0a360f7a060c0c11496554c185828e8183051c52480c114d103e642f881281af4ce4056c2f91075022605a80d7015a144c0fd812910be021c08e864701122d4206bc0ad025207ec289855d010e03e442f851f0c8e4ce46138b1b0ed6481c17b8838815b04a40fd80ad04d2217c27e829508a6143c088881d0906199c06b93392a961dac9038437241e1ec4a73872316490a5699c82eb0a3e1dac9039231241e1ec44038723169a20ac38f8b3884d3217c0a386472672481c3d88723169d02b60fd8129015a191c61240f98c8e3052056c1fb0252051c05684fd0a1e114c61193390b5a1daa056c14710be304c28f80d726721dac3b792072462483c3ce88070d7255fc0aa81571846487c38f8bcd1622483c90f94830b021b9c01c8317039202b416185fd040a196c07c41fb816a04a414a855d02520a5409482c10a2609a442f95470f62021c428853503f50b0651585131462146c4188535010e28ca14aca5b052a28bc42f95470f6e1ebc40a8a66852b28bc27e814710be00ac0fd428f8866146cac4426989f613dc52a41fba3f627c20c7c4fd03d504a605b818f0252088c5a9418f816e50bc56d4129816e09a44f940b7917206a40948223016e063c28f81fb27c22b845c782c10d76110c33395af16e907ee05b818f09f607ec05b818f0a3e0acc147831b10621c2434c86c10dbd0a3e05b818f0a3e50b435d84430cce56bc5bf418f93b6146ca1686bb0886199c0c740b7816e13f41478ae9173e4cf4a13428f8a3e336c33f94f30a260c9430985fb2b5e10f418d83f3051e2dd425f829487e70fcc14ac4fd0a3e551414a8539101248c4a198893023e2b721f9c4bb09822dda0fdc60915d502de50289db140e336c33f94f30a2614742fd89fd13f602dc1f9818fab5e27e2094c1a9044606a445c84b705f607ec0c78519104604a43d484bb2832201c4049207113622fa411c9db087650b20fdc8c303f6208a461c1fb1409108e211934a810f0acc15e8cbf010e18cc1f0443d95d62e3c5c48b7f016e0fce21e83f29173217c45c48c1886e14f2152c065054a0552411c22315d2034421d8822917f147ca188ae31c3a2b72449c893170122f615381310d8a0a442e484b49177534c309412586c24c340928f0a8f5350bc570466b816602c45784629804a4ee40e2454f8bca4ea21a0ccbb290602a41a0453f90361b4200cc31909fa0e2c9ec869b0d3e18a428e84fd0a76202491894312a420062127c447049d006628e84fd0a76202490793d90dd20be400c86f701ba14fa1f6c5810a9d0f7e17584fd0cd6170c1f687a883a307441ef48b9a85e2b9a07cc0f9033122dea178ae88bd713f419a45138a2629922a4c5eb0a9122d60de8f7c84df08a40cb8e1d023e09ba459c321143d22a6a48833090a7214c74090f5037a430a42ac2c721c104d600a80110269214e42981b703863a3a429d141036a3af23f2ceb12abe0e74751473b80aa0dc2216c42d13d51c469be95928d0b27ac2168a108c6f214c87541df828a52d40ef45418a26185437f86710e3a0b149f8872b034e2e6407044cf8d5e508415e877f059e0b14238925e88af1854395871d0d0a0b1431b87110b72195211ac2c70e75043611a810d08ad11c6302860f02b6036c44541738e56083c0b9442d82fe274a0f1d23128ea054c26781e2885305fc54c43eb87ae1ba4282810708a222c43a1875d0fca21543ef93c30e1a10a421683eb091e11c222ec72b036220d42a084730cee55920b9c72b0d0a04ec307817302b5051e22e814681330bac18680988cd71414335488f85d622a23d5c4b50efe105492f410b8216043c016420d841a1b7a0d8c453111d05ce0d8934682e305c40b987aa91631484a0f48af8a12120a44bc8971c3916b617c85ac915b18942e947938362343233cc5070ec90d3633c815a83cf079c14f8793069922ae0ad925e91533eb414f931284e31a84138424b816e092c6b248a797e23592452c5052af51c96abc833d0e49228e1ea85bb079d127625e849c854b03dc15248a18d5e1752107c5570c6e083a44fc0b11605226e15493c491330de45e44613860219fc66d82a9045e184a44bc77110b62d2a15cc2b91955225670e8afe84b30b5c164825891273594571428f972a2e2ca798b92802f013400b860f0c0a0612146c6e3051e0a342ee9416912319c436d488f8a22510c2fa427f8c4a18d4386827f29d522361a783ce91171164a354889861e29a2400ca6b100227c2005c51b0015030627c80c0910f010497d4431877a10c2397c30d0e5d12e635584b88c231b4c308441d864210722dbc2f90b6d1c162be87048e7f070439f488583824eaa29cc4fd0a71051e3958301110a051c26c87010c1e056c23993a48e971d2c04348858602051c381474b857a18cc3a548839452191c6064723861629821f0c7230d0603820ecc3e103b122061788aec90ff55fc0ab4487875a121a43ec23701c1046608c94ee90f7012c1ba4879a07e06ec805486d848a11ac5d040678376019a24dc86d0969033606980d11405032606680c9093521de256814a90eb04dc09e805902591b0ea3f94ef02621b0a20bc453082d21ce1bf85b90969050626b92ba81fb0b5c07e814087f711641fd48718ab64912437c6c5052121b622c86c880e701cc03b93d690d335c462f48678d7a))) (q (q (ReplayFast.packedGroup 6 0x72a137c31704dd09ae1598780849f0544a51424b90ee1b8a113c31516e20c445ea420f845e250a106c377111907ae189830d17a105966018bcd181e0f5c0b241d185ce21120e5c2f50495066629485748033138c00c412bab521f8a094c5090f850476186812a816f158410740ad8d52222a04cc12916ad00ee05c81d08033136c1a3400ba85e13f404c803b015a002c28f83588017006400589dc815b00644f782c315f500eea17803b165e02b4a17803b13ca147c04c8b31035256bc333921f1086481c6c2822115bd02b6a17803b13ca147c04c8b31035213f40568b1d165e14f415a831f101102b62208443163902660d48099015a53cca17803b09fa088408e40ad807650bc00c89dd13ca002e1788515001500ee0f5803b08de093c0d48099285e066425b826a807707ac27e80990a1e50bc00c803b06c217ac4049231241e072c05b80ad15f502de1b0959f08da03fc05480b71b6a164c11341cba85e02640f5824f007617ac1b0819903520ad428f84fd0a1e201c40492072462483c70e8d85015a22dc58586b1041a49aa01dc199049e00ec27e8099285e10741898b2309de2c020ccc24f03d600ec27e8099285e06641b084fd066a143c4038809240e48c490780ad0395093e0f5803b013250bc4f7824f13c506663048b2680770264a17803b033207ac23789ed055609ae3a8826a855713f43048b4e833318f4404920f2462201c3f687dd240e00ec27e8099035250bc00c81eb13da38740cc82c105f232eca8d86f90dee02a407f85fb0cce394c69c8af916120aac3f542c1897e1464a3980d106f222dc30b8ca709a612620f5d5a7035100ee04c81a929e613f4287942f007611bc25b851b1182201c40492070b6e072c4f7403b83520ad404c94f309fa50bc31e88071012481c01d89ef1c3a072c2778b0a8077483c17c86f70cce00ea0e5d38b16a1066625f851f09fa2d3437382c1169d02de6da8c1d08aa1a3a056c3410b590266a17809913ce02b42608199016e2cf20ccc43b083a1b1c1898ae1160a4ff459c40b7813250bc05684c10c12279a056d42f0132279c28f801915e606a4ad38b2909f2066204cd42f016e026424184f7035202b40e584bb08de12dc304885d16a1072e17d80ad8a3e06a400c8afb015a175c219411d965e1fec5734099a85e02dc0d495a70a3e13dc08e809923e62cbc9e1844128550266a1780b70352569c28f8099076e072a04cc0b70352088417d84bb2b4e030c25b8098839707ac0e5411d8352569c00c8af104420472241c01915f221745a642fb85e20bea05bd42f003202dc4ee4433844204a217dc4f7020e0bea1dbc4f70c110c7e90793f500750bee28f924f0a7504ae18d831716e10436095810c8587147c0ccc44103310a9677482471e81089ea54927283d7110459941cb89fa00645998afd033318ec29e4171a13e472c24891a8816f3eb4918880909ee0cd2057cd1923fa205a010c2030bf1006627e81a902e24f8411d8483004202bc25d84bf03d600641528171146e1d8452a40af8476120c0108519286200662998169054a08ec241817100420bec00c89f1063e063c4f780af09764f844f340af8476120c15282f90dce05c415980210a3202dc29d88092462483c90f8d1b113632eca8d94830b02089c4ef80af01560c4416181cb27b64f844f386690206066489f4019854a08ec0b882b30906008405b93e113ce12ec00c959d13de1a6424d42a589fa120c2f780b683d705c40c7c2b319b619fc1db41718866063c0f5823b090600841528a670c02292428c8170854b27b40c7c4fd0476120c01080b7054a08ec2418021031e12fc21980b7062e07ac088845f0a3213145a682f902c6487a262cb230cce1fec6da8b2e886703140f5418f8906063c05b41eb8476120c0108519091607acab6943113d90a96262947283d708ec24180b7004213f4a17848b086607aa0b8d431097e299c1278a3c82c7210c42692070e6a058490386e702c605c415244c189f613dc59d449b860219fc38184d90e021b749d286ec892b22545894483844206a221ec4b702d110de11788b2886710cc5a0426b89fa09ac584443389762ce2211c0b30162279220ec43b01a21f821f9d2f50e3616f41e9428fa5ea0a3c38d43dfaae617a21dbc64f0dc90e2e5f38d1918d50cf6048814a864b42848ec849323990bde059889e833b061c11782a9083a06740a8820326ed0b0629d8807240e0c6c9ec838b1caa3a3424a8422852b4bd4a7b828f8b8e12d2126c31b1559087620e86830cea09341018151030e4dda0f2d5790e4a0cf410e81e484d347348508491235507ee1cd91ac838b3ae473784971d49062e26c93e481f3426c24b91a081af07149b280248183126c25840878ab6155c368402190be0084043846f2b4e030c04cc71301be1ca476e40218252008427e85ee8043021c010812880574ddc07040218132217c25b80210055026642f802113d902262ee8150805700ac4f84087816a022409480990182035c27c87fb10be0c9404395470f661edc90787af0b662002060c0d701820c9407c8a3081af035c1db80870056293206bc0871105030627c87fa8133030406b80990251035e04480d70d1655440608c09023b1fec09440d7811204a4060851f023a035c608411d984630240a3818b184903060448129145e) (ReplayFast.packedGroup 6 0x118418482eb02ca2dcc99c92070f620ff4557416588c22d6c0aec2eb299102b661894c9147d011e73a84610612011c41f8b5513f204e45b2881704721ecc05a923103623eb45ba404787b610bc73a813908c20c242a080ad07fe02d40238ba5144e55040b240478a824f7c73a804714162bbc4538bae808f11841848299057a1ecc9188fad0f62481c1888139008e0c7411c80cf02ba02d218eca3727c6278a0aec15d099d06661eb819886130c245e481670d050c26a678a1885fb19ec958423786e23ebc1b741dba43a166411f820b07ba0dc20e8c4c903764aa20dfc55d068a146a0cbc19702321e3c18681bf298a3eb20dfc553032e1e3c63381190b5652ca08cc119032f059c2e641198aa62f14a58878e81c704c435e82372566127206cc119066a0364111809d01c60bc417585d681c7046419a809d01b2038c0cb86850c0217ac184888f101a191a0cbc335013a038c0cb868b0bae52ec91983fc832f046419a80d9013a038c10f81970cfe1c4c35592310f6607420cbc0b319561d8c91887490f660ff4a92851481c71bbc2ae85390a3614cc38f8caa81b3027406c855d02d2026429e81c90a360bbc29c83110a760c7465540d982d2027437582fd04420264a8680e306760cdc06c92950356006c00e85630ac2076a06cc1e30186036477f81970d0a0aac2db40d98882033c1a081971e1a3b3c0df81c101b238ec78984430bce52721a0c3410d150cd619a8118881b034406986ba845302742de41198a3e0464110842082331ac4289851f0d721b7421082b50cca0c4404e85bd053608a413780cf081a04641118d7d0e7a16ca210c665013a16f414d86090842144a0f1c0b30162161a023c2e703c5009e023802683c702c40f143b387ae10d41f841fb8d820ecc0fd86f91d491e8e3d18ad683c3156c0f047a3959219b4545449b8896179c1e686e3254e565a219c43f0166126c219479f8f3a1fba18fc0b1063d1e7637080552b611d863b0902520660ea481847618ec240fc1c8902a8ec30e743b047819e8e3ca41c98f3483133a4c0c48da88ec30e4c81447518a0230a2394cbb905322f8220cc4690831186ea4387e88bdb186c2f6472580964afa391c4a906de012c0a547218e42451c8a483af22951c863909161074a45a2390c3a90746458a38fd23305791c4ea5d86848ceb0c2c33a41c3838639647cc81b51f0d070e0e18e51036e393a0e1c1c311691c063809121036a437a380c1c3037a42e237cc3b307323ada378d0eb2b16545474443b38d8207ec1d783971d4d07ee1d983b103f51b063f2955f076a0e7c8d1457f8afe4572351c48f092242c2216d107036e130212ed39904ba16542164675861a271a2c2d2d1010250d216ec2a728d1074e16e81d2813f141c18785851f3e1ecc333920f013d07e60fc81370e41027e04f86e48b4b14342d2462980a2417a2a7c4a50d4613ca221c6750536110a04cc2210a9e088c04e833b01324edc9a786288133088c360854f0d76034404e809902fe037c7c645f581ea47d40a942db95562a0442e8aa484ab0b6c01882548077037c01d442d80aa0dd212bc2570e72067a1e4c3c900960dca20cc3a924aa1eea0d8c4530a1a1bac29684190bea06c427985f10d0e11cc00485d50b824cd2005c00b0859173600585cc8ae7002c2b946ef80163e6a376c00b0f3d1b7600594b88d8f002c3df46c180162b9235dc00b14011ae60058b9a8d63002c63a44c78016131a261c00b09851aae0058b608d17002c5d1468580162f7a341c00b17b119fe0058bce8ceb002c5f6466580162fba32dc00b1869191e0058c4c8c7b002c528463b801630e2318c00b1475185e0058a468c27002c50846098016307a300c00b180d17f60058bfa8bdf002c57b45eb80162eda2ebc00b175116f60058bc28b6f002c58345b380162d222d6c00b13d5161e0058b2c8aeb002c59b455d80162a222a7c00b14f914f60058a748a77002c4e9453980162a62299c00b154d147e0058ad28a3b002c56a451b80162afa28cc00b156914560058b6a8a27002c531450f8016310a281c00b18b113f60058c4489f7002c61644f980162ec227bc00b16f112fe0058b20897702cc60544b7896e12ec25f81b720f612448ac44c5838206ec86144c1a28243d40d99172897f43f42489060897745a40db9100896f432c82990c880e301c49b1449d8d22199201ac30f00690ae615c928e89370dbc9cd804b1c851266286854689071bbc37880e0813f027c90b94e688e354fca90446d816202cc539444380162f020a0c615103e05042c394a28883002c342443b80163102219cf271e7a0ea479f44299eae0382210c00b17862fbc3e482bc82cb2fdc068816486a30d445e68899179212f48bf441d8d56140a04ec00b01390d060058340876f1cc4210849e86b30c2c90c9472868f149435a434188522c1a0f4c1c903d10cd6ad38168835352ec5dd400b801606a2191c0d30f45002e111800a863f02cc5874315855e06146d542fb959a52cc5ea42cf855e0b0e0c286e28347181c0d195190c610afe06989fc8503155c223854e816f49ac31980b7055e1ac419193fd05020a342f1887c857b0b9c63b41cba276443c1d68e8a822f045c0bf82bf039502b615e9421059e0b1405684712a6e20d20fec4e103f90b0608f849c84df0a6c13742ab8392)) (q (ReplayFast.packedGroup 6 0x36c1748bfc815b041c6178a3d087602b45fe83f70272189462382f90711041e51e80db17fa52cc3b787490ed648c40688107188e188459180b119f203c461b842f08ad041e06d8a3d29622ff206dc1670875036618484370ad50186a5d8a34809b2fd42388a2680671364adf402b8a5a09ea00bc6f302b2036428680330056005c2ee86d70db24ac4381864d02b607f42a340178056018401986f302b203649ef8e7502920514061804d091607e406d8017030a079493a811703ae041c3354117822e04ac79583ab1c8d04ae20c83b51c7d045e7228f471e52121c0e540178de6056406c803300c201340fc80db06a6005c24593df018600ac0a281b11e9a131c3fb8821022e3b9c7778eeb0afa168c2e841179ea2131c3fb882108323cbc6bb86511e590136379815901b201849ef80c3005604fc0a282b5006639d405a812b061206c402680db022e047c77d8ef31df21b1c76f404d82b21bcc06c8033009904ae379815901b2143401582b500c205040a4803302ba013609586510099057628686eb01b600a40f285430706158c2b0816482830b2ca42925e81b70db4aae82fc80c300cc379815901b256a422481411a0d00ae01585dd0bc61bcc0ac80d90a1a005c329854709c6193c958925f0ce20b2430f402b8de6056406c816700664f7c73a8017047a4a9c37286e30cf600ac22480c306da069c0ae930b027a079403080b501b618140ec818d10e901862458689026a064c030415d8de6056406c86e30dca19ec0d38033047a00ac224836d0a864f7c061842f0d324a9c0b38e7503d202d49e6868902ba052c04286510de6036428693df24be0b940fb8761040606f43c081d705ee0c4c16041bd897a06f408f835117422f7439783448407108c07a87470e9248c43da88110f0212f450e8817141d07de0d89523040505760a1943d03ca05720f4c0330de6056406c850d1cea005c06d86b30c0a497c16485f909d212c49958804834f1cac0d341bd837a42141c89092837b1b1c1ce908280571bcc0ac80d90dca1b8c953816700664f7c73a835307b602d434493cd005604d409e8193037900ae379815901b21b9433d93df1cea063401986f302b20364372867b047a00ac1b686e306a64f3495383db0d12059c05a93df1cea06f40a181bd010a030c0ae87610e4218dc12081e908662a120f4c60d038206cc890838f22210576184815d096e0a6c14e8ba4837b07ec030cc8b02b900ce379815901b214349ef80170896179c208835300561954307860500c208f437286e310b200cc24d40618186059c1a980b51cea05240a2813f07aa501c11281ff00c20dd433e812880c30f4c987838d26fa54e42d085c500c21dcc0de81e909263b0c759841f1cb507a67398e6d083e39320dec1bd03d2124c075913683d3419c7b4841f20dd06f60de81e90926474c0748fda83d342740748f72837b06f42ed8c9280c307a411c825300c209cc0de8ff503ee3b82139cefb09263d3a129ce4b092638da11ccf1509263bc20f4ce451e7a03a476c41d7816602c45944185830a075c1da83ab2055075e73283a91cbd061681f8e63075a40a20b2d27b003600741aa402b802e1854015865482bb0c245508abb150609c44e7415982b2181430782cf02ba14340ac864d0bba056cadf84b882bb05a415681590c1e18140c2930882b30abc00b81650c3a05740ac84db1eae03842ee82c282cb057400b81652b4e4fc438e82c7058a0b249bb823901c105960eb81e90cf605941674239862a08920f4c01702ca195495882af09a211320ebc01703d2136c2fc81d70a1a15640b280c3117613340b4818d0132078c15786ed01be10347688ecd1db607040df844083d350440b4801724be50440b28655009a22ec22581e884071ffc0ab88a50ea107a62ac836d03b20634157822505920b9416282c7085e1b8c35b95cb016a07a41089387051507a610d8289018607a40d8842306f203447d88fbf07523ef20f4c1e904063ce47828f351e6e3bd47928f190b461b1c03283a9038207dc2fa4203840612442128efc840710947a541e99daa3b2c2488ed882cb057400b85e30ca617740708165044a05a4101850d0bf2138c2a341658bc617740ae80e1002e5044ad98221066e0ab426d86d3051a0b5c2fc415d8ce212e426c86fe805717742f18017103e1c7433882c90055005e32481e92a26192c0f486f301b222ec00b8239055e1b9433d85650dc64f3431284cd02ba1a640b281fb010a08949d695bb0132569c31b84330882140c0bd858682cb13e427e865b0c7613dc0b285270632034c1f5862109f508e637981e901b2005c3258239079a094c1b182af10b1094e0f4864b0472209437980d9002e0f34ab583d310f6094cad3862104e508e611c95a70c42207c139c15d044908e60f486f301b208e433d82af0dc908e62e086f303d2036400b864b0472094c338815d01c20af437182ad044a0c0c0ac84df06221eac13b827329410c4638892e4857b1adc388834284a71bcc0f480d904a61b6cad981850c6a089211cc6f303d203643028415030a22420f4c64503d1045e08b8a3483d34ac40ae8d4127be089208bc9cf1416289c08b89e2836302c4a27416589ee12fc27e80d303d1057633d86ac815b0c340ae8c2e808f21241758461008e2d6c0568165146a19bc4fc41659092) (ReplayFast.packedGroup 6 0x6e4005817f8132033c0e48337037e3692092c2230372002c0bf80d3837205cc04c80d3044614a46c2876b2462483c045951d21de0bcc2838fad024a15d2045c08b0536103a0dfd207040e395428e417d816205f4a2c8dc8837305cc04c8223013a17bc6e4875d240e4ce4309417381a6569c114822301a6569c2d982ef0a3e05fc04c80b102fa1e5c39a8791240e51d42658d850a25034e0b3822301a605cc04c81bf0166030c11080df081a3b3420680df018602749db934f06763b3c71a81b91da106fe155853c82e7088c06180d3044205cc0f180df040a0fdc04c809d0a760c5c0df42058d2e02cc32584351dad078e0b981670132027429d86ed037d05ce0b3822301a6026404e8441062e033c0b981b503c60d142f741e383920814ab0879a82e70264111809d0882033c06980b301da4f3c3a240d38662034c11181670b0e02742f582ef0a3605fc0e481e302fa1e443cb92070f321cd4305898d27861a14281864702e6362430b947308dd0cc60b38098857f0d54521833114ae10d431e883f057e0d443308a5486630d441a0833114550d5631e8351068228ac198884914ad0d4600b8a528683059c31e433194aa141c176830f0eca0cc44f387b110a214d410f89fc866b215c1ec42f785ee118c8f343298cce56c43d1431d816628a218cc14f029a11d218ac04b046d0c2e2e986cc861313643bf93bf035903be05980d1086a03bc3a28747240e48c415c43039e663cf42488ef685fb0bf4181918d03fa4722181c22703f6465217ed1b1230606348d3407b8a1201ea17dd199031a47720c9c52d03264f5a17bc491091e42ca173c38d0ba10b861c684c685bf0e341ae42d7871a0d6a164c38d09850b0e1c6837c85830e342ec400d8756003215ec3ad00190ab61d4800c8117022c00642a9887e003214dc43900190a361d3800c85130e94006427f8762003213dc4bd001909de1d0800c84e70e7c0064255873a003211ec39b001908e61cc800c844f0e5c006421d872a0032101c393001907f61c8800c83f70e3c00641f9876a00320fbc3af001905ee9c582fa82ef05ec0bb4159816605620e8c5a903a1062617f818883a70b7c0e9401989e2006209cc511027107a65b1822683cb0b3412a41db8b1e0f220ebc5a50139072e31c827e82c7141c0b14125888e04920dec483078906c699f95a50051069e2c7873a83271424296877d08a656c42e28481244a00440ed4081887a14c404085470c962282040c43d114214c435784d90efe12bc04093270bce1f9a0c6c3a3001905d692f81750dfd062e157871a830b1aa439c417b8d46428c24b91de806f46fc8d89097096a124c05a803708dd05de84991ad092646ea0b2c42b001905760c594a3082612cc1ee886681071724041817682b302c4599404d8c7e0134a998ed08283114c97784f2827319dc917402980520f54006411786f20032083cc690cda2f1a06cc21d055200cca4b841d033902b61fd8150809b03a40738e3c808f0f4c0fd800c804f0794006c027001a011c600804d17f232bca1080ac809b009c00685fd008e3004297804d115a0364013800d020e2ffc17c8cab0eba1f740238c010bfa20fc9808b64809b0c2406c83e5004e0034083804d17fd0366006802717ea17f402388491801011e013800d0272045c33380d9004e00342fe81411a0e1384420804701fe4f220a0c5270a0e045c333800d004e17f406c85090dd22fd4662952107ae1d8c3b384d50fb2113c9f683b2822f003401381170273041c5ff412b8a5a114c1a58d35082d045e013921f0256210a06cc027001a289c0568027001a03645fc85fd022e2ffc73a87ff0eba04ae9038046822f003401385fd06361c9c0808bf481b3009c06c876b008d0366013800d17ee036418485012462509c58680ad001a009c91887ff05fe0a9c11785fd1cea346c5ff40db8c321124ada40d988a214ac28086e90d42387408f80af912e1dac3b683b70e8501860599264804f059c28c8167004e15cc0bf80b105ea18c404c833702fa07240678791240e081c67e84fc808f00349c58a26804f088c25f400d815a009c0068047001a20fc013c027299e2902013c061004e0c3c28387650d4a278a030c10700c22ae204fd2a7030d01860838a3f020e009c592922d061e52cc0bd920716fa1ec4682864307fa0a5c06c8bb4804f041c030821f05d6009c5be406185da0c3c19882ed0f6648c4a5d809f00c214ac35a821f16e5027e0068329013e0c243d888511a32040405a409f815a02bc04f830f05c2282a057c2ff05da0c3c44d9498813f0c3c06d80ad015e0c2415782e71152027a057c30f10ba00341948299015e205ca1480b50f6614b43158d071851036e0838a3f020e0b9c29586b5043e2df2006c0db022e00342b98dc9246202b43d98817061204ac18593fd09ed04ae00685731b9248c43d99494822f003427e830f020e19e42874107802e02b2006c00d01b7143c00b843a801b00341868630801b02b425f800d0612036c3c5863a81b702b425f800d0612141c05b84fd0a4655342b987b90e121a6405684bf001a0c2415786de801b15cc17383290532003405a821f09ee0d64318400d8ae61d3c32d8299015a141c3a5845309fa16fca14883701fe003427d40ad81b62ff417580ad189228f429586b516f6041c10f8b22820f)))) (q (q (q (ReplayFast.packedGroup 6 0x11241ae42bd888a0d72150c54706b909f62a2835c84f714341ae426f8a160d72131c35d0a1211fa127c3b906b908fe08b91b2846b4a1ca7a420186ba341c224824e80e301c488241bf80ee211a013c3d1004d05a67d3856d005102860508e5482cf116c0d6412b95162b5c42e8ac880a7014c19e4121a2a245cc8b684192041041e1cc84c50981027657c93c31671006e8e8918d055a472200cc10706ba027400c878b02621df4ae1879d0dc21b1493a8121244a0b6400d812b07f2001c0df412b8dc256c43ce852d000e04aa083cd89003221943c5813106ba14b40b38169029208040a187d3096a1a643628d07010a0c5411a810723d247040fe919e820f154c3c7823f0b96041a11fc0d101de21a20b4c131047e05a4137822906821c94ab84169847e027400c878b02620a9c13d8263001a08a484c840102d24c9c912801f256254e436287a3247e03347ef4263a51612d41a0858f04c509ee13e94ae84df49d44379224847f027400c8131047e0514a028653001a08a484c92750b9d08fe04e80190f160b74329801102d2003211ac15b2561003611a800d232e0af48f0400d83f200348cd4235866e3aea0b4d099080255c4958822924ea007c3d191e91d8e07e48f5409d8262002c1ae852d069600ac0dc85470d8a4efc285809d244a05a40089405046e00a2117c27f044e063474c422388d64a0a10ed15903b645120cbc1970aa5077eac88199843e0332095c4a906e20df423d401986ba1e2c098852d04460064284834b25664f5c35e86c524ea489400d80110242052c088823503321a3c2ac82d9000e4b5c22483e28243114c29681312566142415381df028a04ac03d401984461e2c0988019054e4e54a1b86d9024212d411f802682431a442869437272a14b493a81210966215422c869324bd0486912801b0a1a1bac2968121059608bc96b4019844614b43c5813102964d1410e8027005249d42a282910d8a489400d940504a2545c16982d525ae00649318559045f341c1f1421d845e087432681b8843b49d493385bb0522501435e821d0c2108be296822f24ea499c148940524c21842117c58d096a12c435e861109b205d2111c52d0f1604c4184854702921f4c25a95c30d7a08bc111858b0c9a05d2111c22f026214b40a487d3096213a425a86c50d7a570c184878b044617b492f8175058e0b142cc828b1cee4962111c22f026205243e995c30e464f7c0618165044508be098852d02921f4c25884ed09d613a425a86bd2b860c242a381430f1618440b88691045e503422482ff018647cc111c2231ea10876180819884030a9c0a186cf04b60b147e382a282cb4f7c00b91f28117022c0a3c83f253d022e005835d01be0d6c21781470d1a02d429280d1022e33fc7de808b07ae057c213848d0fbe14143a1408b81160d6c0058147016a045c1ae868d01a2037c7de827b08922d9c6048c0309de09ac5e58ba704de0bda045c00b028e02d41ad811701a214941ae852f089210bca59876f0eda1ccc3988165084e189426983d70e1e174c34c849f023e2d740458a92828f0d7404084490a52051c100833f17090806100814683331434455414786ba36240058449054206645b38b5916de0c4c0a3834516a50666068852900160d74224842f062e066460593df063e15ba0ccd3390ede1ccc3b587d701a214a4005835d0a5e11241ad842f07ae066441984270c4a1afc38a82c5043a14341cf421d87ae12ec28280ef043a0fc2150c35d1b12002c22482f907422d9c1508b5887430d74040800b08920c5ca648c08873f1cac090439d8cb20de21cdc523061e47fc9f94399885a433a1cbd28705cd0e56285932286830e541a08273001a461a1cacebb232e08748da43938726462474d827322f90e4e1c9800d043a46821c9cea303fa3aba1c8c73b08f6155c1be801b24490e3e15e8fb301ca3ca21c6c52d25ea1fd40d6437d8ab20dac1f1416986fa14240b4437d850a0dbe1b79197239a0a3475d436f86de463c13f8ea086df06340068eb4813b136409884d7013a12cc35b850b054e142439184b1117a15141b78029054e08bc93a82a3058a0f7a1b7c09d02620c22114c22906de09cc13b91e086f3487ca418dc907d90dbe75691bd03f246d21aec00b02d10d6e005844b02d10d560cf842882e3082caab40f982e203e4249848f211d0d461a883550926125c7de4355999a3db21a8cfc51fae12447bc41a78dca48440d386e0869b3cf472181f91e7d0d0675081fd1d590cee00681f91e550cde76082ad1d410cc64e68aab151e2a8c17c82a085ef2a3c1fa8aa285e71b5415b403593b200d44eb42ef81a228ba158c2b105de3f2c1138fbe85df07dc12a8fba85633f247de82391fa10aae1558fb31f7a080c7e842ab85563ec41568fbe855707f412a8fb484533aec76082551d59088e1118f2904063cd2111c255055a3c920ebc34d03ad08863c986330ba5081e9ef8b16840b2a6c3508ad883c71e1c3fc41c98eb60b820dfc52d0561054e07580e9271a054a0dcc033035905fe2d3817d85c24c1c16141738abe05cc8ab849722dd05ce248857e806f0bdc01b412588960d4a069c6e306860c441df881a8017059c005409981ce03ac727400b82e606e404c800b05e605f4111812501a616b2092c2230a7a05cc0bf853a801705cc09282230a7a) (ReplayFast.packedGroup 6 0x452c1e08015229a15e40a19013027a41d407b848b00ca0b840e487f704c2208497a82e70b5243ea001c1710782005418c8091078604f40a1848b000600f4002908501ee00e4888826500d6072201cc48b028604f40b883c307820054001803d01220c64002908501ee01dc147826126623ed403281c8800b0dfc03b848b05c21fcc3f8874d0eee486c3a98f75000a436484380f70992444c147804904c2467496f824508d6000408440058af2122c17087f30eee3dd43fb88210fe21d4c1e082c105ce06ec2a885a3013642dc831911501ee08647c880650246035400280391e1e07cc05e409b80ee122c1478261013651148fc908881374cc46768fb6807b40ac7f3902d0af2074417090050fee208417385a319da40ba001c1710782005418c809107860dfc03b8143027a122c0c8812f0afa0b843f987f724ba20846b781cf03ee000c16f809b107a43ac02490088007122c17087f7104235bc3f988270002000c01e823b1fd640240e48261051d08ee2be83e905ce15342d1860303ba02f477791f91dc502f605e80c301460e820fbc48b05c21fcc92e857d2076403c8008ff121ee0a3c0248eed04c2413403884671ec60b7c03280030391073e0e082c0825f122c09e83c301220f0400a8191028640e482383e9039e3ffc0978d5e839f050c245813d078602441e08015032240e482381f720920fa47f7831900ee166c0e741f7825e1d7a0e7d0470b060dfc24581cf201a099403582e10fe61fc492e875325960b5a0c8c4690832010416487f324ba1d3416f85770b12160c856819121e505c60b881f706b60f320c8d303047606420fed175204610648aa41f7827a05c40d684d905b20f2c1504171827a06b426c82d903fa194c150414f82e207dc0a7417182e2089c0c6918082e305c48c541fd849207f415691bc84af09240fe9037237a1b1c8da423381a20afa101cbe1046630220fec20303fa4782124d187232e09548cd4233989e316c3a78bb8833f283415f8a290492286a0b8c1fd2345053e1d58255055a45f2097d25305c103060b880c118ae04fc0dc40c182e20cfc00a82d906a6030415080330372136c257813f0c2211cc12c878c818305c40a7833f018204bc2dc85e8825f0b6411940c186a608c416c85df0182120c09f813d025e0f3c0cf8233806612ba0cfc2d9094a184412d9399024212aa0b8c1370371053e09881b8824309bc0a79238803717ec03087d50fb6481c3b382b8802b05c40a1948f002a193c00d86e5046609741a9813d05b20614a9886570462164c33382a1060200ac0dc85c504ae030c27a8085001617ec0cf8275016604843a3923110fd09d65258c0b16620bac05880d1080d067e040821502b255bc18f4121810a02cc07a80ed0552031c3b4847480370b640b8813d00560c04a478143046609741a980150bf609d412d801b032e2ee43d08bc480370d4c00582f102e2050ca4780150466097409e802b04ea096c0dc85c505b20a8427a84db0602193c042848b003604840718133033e11d406182250ae2031c8f9840682430bc412d94f7032e04840838a21158207aca64401b832e006a144cbf30532308a13ac59324c5097622983a28037006c17d81f705124652125c0cd055508ce0b882d90096165410dc2dd054105c6327821b02e2165400a800b05b20cfc1508301075e4bcc9cc8375029654e408a8131009a00cc023838d19160b6415084f506020ddc1a985fb14420cc418685c302be2b0a10dc171002a0b64180833f054255741d785e7049621620b8c64f005102b609886bd005500563278149027e0ee41d882d90052011c2ca8381090600541b28151224602b200ac149027e0ee41d880290b2a120c023801506a6051400582d904ea0a9c97a823328ca188c6a29485082a17c42f981710626556c1ba953904360892119c2d9033e0bfc22c83b7046612cca0a831304b909d60a4813f07720ec40148595090600541a9800b05b20adc071819f01c20c142f9948504ea00aa00ac149027e0ee41d88353028a002c16c830129ae03cc15782b3030a179c12b82a100560c14a0392f50052137426f91350b2a005407086630be60b8c18382da878b1bc40e180e701d2391c71c81b71c750b6e16c82a109ea0a5c00f846d2b2a0b6a1dcc1490c9e0cfc01482d9060255721dbc2d92ac50ed67e581f91cad026687580991e110ec64398cf0875f015489a43ad85b2082a11cc3ad0472471c12a91a4847307dc11c91ae875b476c8db8227239d0eae1d5918922fe08e48c843ab8756468410191c2875707ec14491ac86bb12641ae416782ce0d720b2c16506b90e561ca835c871b0e341ae43a9a4c20d721d3d2b106b90e96ae1835c837306e41ae4207840e0d72110c22106b9036e06d835c824b04941ae4335866a0d7201bc03706b906b60d6835c80f701ec1ae41a7834e0d721d1d2eb06b90ca6194835c81b303641ae408381060d720c9c19306b90406080835c87434a5c1ae439f915e0d721ccc5d506b900ce019835c846f08dc1ae435386a60d721bec79f06b900ae015835c86970f641ae433986720d72094c12906b90d06424835c867f0d2c1ae40f381e60d7219bc7a706b90c561ed835c862756c41ae4309ab6a0d72180cd0706b90bde9ef835c85bb215c1ae42d98a5a0d7216ac50906b90b4e297835c858b)) (q (ReplayFast.packedGroup 6 0x122c032821d2206406c83d8741052a03dc03690cd04c2003e96f816d007e003a032c13d000600c40b3802f08ea00140d6845909da13ac25a83a50292050c03290fd202a1d0414a94f9050e432497881d52632096c8ad846b048e2ef2032c13d000600c401783c7002a059c23a8005035a13b427484d9096a0e940a481430916169c032829504c201ac1df887b0aee01bc8b2907d204235b4036895c80df169c0bf806d00823f92035c5c705b20d8c0de8ced03b10196245906100da05fa017c005000604f401883a503b6052400c8295220243f412a9102800b04f40018031074a076c0a48005005e0194035825522e901ae0178005091616d4037817c80cb00bc2da806f000a122c0be802f000a000c09e8031074a076c02581490286122c00c8255293a4e4490e825b00ca3fbc82d90af048206cc116406584b6065413280650366041c4368ffe80cb0994a3c89cb01a23d82017c005000604f401883a503b6012c0a48143091600bc0328019293a4e4490e825b00d601cc81990df237206cc0bc407384ca06ec94089cb01a23d72035cfe92126415c84b81bb094d01960178005000604f401883a503b6050c24583c7002a019484990950b5206ec2bc823505c101961d281db091601ac13280652066019e07b81c880cb13240f182e0805f001409e800300620e94025834f0292050c80a9077043a00bc021c3c7037101062358397059100be9c8921d2192456c0db8178800b000c018813d0292050c002802f22ad00c60258077077a024a017c04b05b2122c017809300e601dc0ed921d212240c48d6929b236100be1de84312122019c81840058006012c09e81490286122c1bb806f0b6a0e940ed800520f2428c0dd802f078e0b0c00a87cf214a20842bc94f4805f0ddc1d29391243a202c12d86e515150016001813d06ee0e940ed85b500de06540258143091600bc132803105860064a4e9391008251e400281b321d9010643c8d511ebd00c613281950f9a1f443ab8787024e4c6c07b8878805f05248b84003827a0524001802f006242ac1329170806300c4001913e805f00c4001913f000604f4855816f008600bc00181430292122c0358065208a03dc02081270eb21e14329923701963ea42648fd080cb01ac0b78043005e000c09e81490286122c1e083cb02ce11d404a8041203240c481f85b505864af4264404180821c62021c13d0086026c024c0150ca9010e00a8031005e000c09e81490286002c16c835300ca0204082830103720a8403b84db09ea026c99386e50432199c02180a300920c8c431956f105d028e00a800302860974005948708ea0fbc11880d1033d01960328353002a000c0a1825d027a002c0dc830900ee4c9ca43847507de04cc118820281370e1c0dc4065802a00c401780030286052416c86490542136c10c8043019a01260098571043e02f2021cf971f523d7c7e48fd31fa201041f485a903761c12018cced028604f414a8133003211d404a831904c200bc0018149091600c4820916b214e010407b8049078212d48d785c700da010a024c48b002a471c8f1858307d20b5c3de8753024e01940368fd5266246ba018c13d052a006404d83c30aca04f414a801901360f040158143027a0a54099801908ea026c1e0801503b217241e1825d02921af407080490dd600c40f286910b3d012609e82950d7a0a0c04d84a100320f0400a8143026611d4a3f83210b920c64001800b05b20484998804901460fbc10f8b2f01563cf420f8ed88157108c174831e813704f414a81430266006423a8319096a06b4a7c85c7050e0a0c35e84e909d60844024409781ee01c695682c2809315c40f780c3057a05441d04043808203dc09387550eae1d3423c87cd110e15440b682c321ba01248d8403985b20a82017c003232d00160dd9478800704f40a48143091605c4001801925ea001401c901320ea43ec017826d277e454a017c06b2ab2431c0b680f700ee024c0228f17005e4b7c3aa875908f21e1404b8fa32a0e4e9c0ff8071229d00e6002817100ee000c0498045005e006497a95590286097409e800b091600e402190b720aa3c0c0b7806b01ee099409387550eb211e43c280971f02541c9d381ff21b601c62d781a08087002c0a1813d04ba000c00c81712ab24bd403b8093008a001401c802f029209040388a21008611ac04d8a8b1536040c12d8657015609941338ef3211602c405985c50cba29dc05d8ac0815705b48318f0f023602ac058854b0eea060204dc1c10366444488b85bb25d901c612e955925ea00e40408071038206cc1c3911080e301dc049802f00e24bd4846407184822a5453f8a8f27562a7c232818f2ade2a7201ccfe71ff240140d98265151e272c54a82eb0a02055454d875d0102481c0bd40058006050c15680392096000c0b881430032001401c825d0292002c2348043277e1b8a021cc11007b2b2414e8be480730e1c0b8400582e20e1c0a18149091607f2001c17100ee04f40a481430016122c1e180910782005400180050322405c80e80391eb600f405e81dd203615f41f481f31fee357c02187c10f8e20a439692e10306407c8fc9002807b039c772403980e2037c2cb80391dc900160018171078200541e18149001600147d1807101be165c78b8039843e0c7c05f8422800b000c0a481710786) (ReplayFast.packedGroup 6 0x1dac31686272462483c06e86f70cd20de2012c35b06a6003c0248147004a0a5c5338a6905da0c3c31785270c4e0cbc316832d113a1ecc7cf94292462483c1ce40498002003c14b80df06b600e427a83330f6648c40668fcf1cba03acabd4025852e02fa007c2d906020d6c005800f0bce0d4c00a804f004a2b040248075066101262f2835b009100961ad800f0bca00540058025009300e426d803d828e19241128f57103100961ad800100920f3c1c0804f07e600f4012821f01ad00961ad800f000201241e78381009e0fcc01e800b064e177c2f2835b0072136c26f8649044a0d54012935d03da07c4563404f86b6002c00785df0bca005401c80ad09b601ca01ec35b000201241e783810016003c2f3833f0bbe17941a9801505b2004ca9c804f067a014c30d810f0d2200f4071803909b6001405280250f463d4c8eb80eb1d8d00f62f3835b07e600943d1804d06622884545803d061a0a242808f66809f0d6c00080492a720f3c1c083770016003c2f3833f0bca005408a8131026e0fcc02b8059009e009202cc04d144201640af8c0880b30a7418682eb29922f8202bd53900ae013c0268ac102be288202bc35300b2030c02b86912542062202bc25b06a604aa024c00f0bca0d6c2f3833f00020eec1ba93990182004402880550e4a04c41f983532a7200943488329009a02643d28a8a801f00041ad801505b2002c0238029001e052c09884a3095a012405e80bb00ae1fd464586e30146195205ec35b008e128c014835305b216642ce836709a2096c0cb82030fea214c4ea8a8b03d60d1205dc2d906b6086a024c35b0002011c2518cf100520b641b28363025a120c090400f86b6000401480490066003a024c101190a1342007c00106b600a402a8137008e0e046788353002a0b6419f800f04de0d8c2418121005a042c0a6840902ba05a41f98c8b0255003e09b82d9096600041ad8029067e015467883750ab202ec6c4800f0092084c320404986b60122007cd89002a003c2aa40bb80020d6c014800b067e4e6400a8871028e1b0c32a8c8b01471894044caa913aa2b04175838880eb1cbc921406583ae0ea202ec00b0096052402e81db243a1b9202ec1490286028c03281010602138c019804b027a0dac673839f0ce652740498fa700ba01d405d86e30bba022403940bb8292050c019839f0ce6199c1808ce708be040405a8517002e09bc1a586990da60ac405d80bd10c6087c0c388810caa17ec0d1872f0192141c37d884d109e1cd439b951b065609040b18a168193034453540bd802e446c191821f11020e6a05dc149105e087c0c395bb047202ec20f83028177039c058860d14dd02e6431911b105d02ae22a865d073d028e025807920be0dc434081490dc9026e0b58e7a812f398c73282551cc102567378e69055a39c203bc27b0b1501ce324800506aa0892036c80305b201b411b801300224894046855706da082c1be40718b321bf41b880130022200c04683ac80df17149e6806d244a004411b406d872212a2035c06b1d56095475f406b84e607e48dd406780ce473475d823d2369019e033827f04e646aa033cead044e3ad2032c001267d010e0a783aa8083193c1844021872608bc1c980211d3a07ec752403f801602d2017c5b90016194c019824f016a00bc01f91cb01f246a4139813d1d6500fe017800b0b72194c019824f016a08fc017800b0b72194c019824f016a1774327818d044e09fc8c28eab1a7e1f2c09e830129460d440cc95ba805f002c2dc86530066093c05a803f005e123c8d5827f1d5900fe05a813d053603e2017d1b5239a125c11e90ab027a3aea010c393047a0a348bf400f864212241518112800b03840c3802080072a7c4e58a8f0d4a2a72000c143027a000c01883a5096a06b40b384eb09da1164002802f0002003c1e38475002a010402190dd223e10c4818829529f20a1c01f826125e2075444293192361010e001813d00620e9400783c702ce11d400a8041000200bc00281ad08b213b427581db096a05240a1848b00860a54a7c828704c24bc40ea931904b601947fd822321c9019603290332372090403740658e7e070403590348087448480390b91eea4a4c17040419a8a4e6405c8394801f00040178005000604f401883a503b6012c0a180192722487414a90b9224e419488f9121200e07040bc4001805e0014001813d00620e940ed804b0292050c2458001001e0104a4e9391243a096c02182551f3245042358232808741a489d8f97217a03dc0b6803f04823dd40e0877b01922722020c13d000600c4021400fa0163f8c806806d02fe0952000c02f027a000c01881ad08b213b427584b5074a076c0b3804b0292050c245874100ea0a54a7c8287012600b413092f103aa025498c825b00ca003c2d382e10fe23e4c161800100da019c39f905d0af60102033cfe1110a3fca007c48b001e41247ff8243024a0462007c00f20b601b4033400f8482003c857806f88d62ef2032c065214640fc876800f80da03dc007406580ca3ff482181c100d7090c54540658b4e019482c90a9007e2212032c06d012d00be0028003027a00c41d281db0292050c245802f00ca440480c907922ae45a414a80f700da169c130807080cb04f4001803102ce00bc23a8095000a06b427683a503b612d41a781490286))) (q (q (ReplayFast.packedGroup 6 0xa4195400f8d9605cc21a872880130014003800b004e0bdc1ad835d09c6000402383cf0bca177c0088361004604dc00a8009001d008e003835b079e011c0a5864f190a0e9a008c027000e00141ad80470bbe019401b82f706ba145c00883370152008c9ea8030806f0c344444031806205844ea8a13111e0afa018c2eb0ed6481c91887b1013a0cac017829f19f22ef2017ccf9159100460138007000a0d6c02383cf0bbe01942f282f701860dd4a9c8725009a0454014830d002100a64ea829f14250046010802705ee47cc70c876b240e48c43d8859101390016013802b000e0bac1ad835d0002020c00292d106ae322c4ea8ad9061a53249c58ac10ed653841b0923115163eb45644005800e0d6c013835d09c60bdc0058001005e00a445194350bca1614032801d0022052c3278225022604e4002402f800e0d6c013835d0106002c01082f709c60bac0198001010a023c0488143027a0f0c0df83430caa0a4430a82250e5e030c8f9802f018e15c42b385fe805f03b43a28749240e1ed48698a21065500ae17b827b000e0d6c9de8d45075201949b388a2801315a409d910b058e0022013c2eb244e00845348523061e227453380270a0e066c88d81dd0b863d9c3d892430d3e1a6c2c088510a921c2a013ca670cf227b2010c001007d006606984d08027001c159806909a1003e112800d82b60012003c00d0ca6001a006c001000e0b14007933f10060032007c001007e08a400780190452004c0008007058a012c34e83710b320784042813d0286052429b803704b605cc1218a1301de2ee200cc0190026051c06f824a8033001c169822900260b14000804b06e2192c18583988027000400980190dc64f3411440198026003415782b3056a004c0008007002e11bc162842f0d3a200c00c86db004e0dc42ab8087028e022c0d58117004227344e886970691009e36d869d056600440288055035e045c010802b004e07e48d890dd2062447c2bd805b1221009e73d80971c82009c754402ba066437c79b91b9004f091c0598a8480431c0404d401990060bcc2cc840306e254e409a835102ee006413b8255038900660bb80191d4a039479a401980d607e42498e6a8027052400382c50dca004c02593dc8027000499f800f8286095a003c001001e001c02e81490026010c14986e28027001c0009341027a002c05a829b04d1001e00080072b4a019a003c001001602d40038047279a4ed403e829b069a1eb478383b509260394736400f80160004007813f00264f3405a829b0649004e007814900cd003e005829b000202d40098019100600049e6834125a2001c0188001109649ec1c193b500fa00442ab814b06e6044423b8263001e1eb200cc0130032000405a8047027a09a200cc02f259d004e00080b50362010c010813d028603e42dc85e90b1a01dc62b8485032e0bf2007cc8b05220812003c019000e004c5c182b1008a003c0ef80928033004c02280192ae2010400980450e2e024a00cc013003234fc0a180330745006600c840b00810066003800f005e4b3c1844015815601fa009c00700cd003e0038013001e56ec03340138e2e41440108629008d003e00380db00ba019a003c0010f060004003871724f5001e30c80012676569432a4003817e00d2000c2d90602000c003800123e60052000c2d5067e114c000800f0d3a000c00c82d903a6004c1cf837d026e155c25892b300c648940378717059621aa009c2d908a60b540e9833f0d3a4d142cc807b0806004c43582cb059a1a1c03881410a9e064a00ac007067e10bc00180c30c96005401380c50056051c04580cd14ce1984524402b8002003c9a284530006006416c80390056018c09f81e48073114c0078001268a01ec008801305b24acc99a813f011a0794671820a804f0004007934508a6000c00c82d900be009c015933519c601c2015d34500f6004c16a94150ac217142dc83e304163344664825519a9009e000800308ba09e42d840158016114c007800300320b641cf837d026e156c2ab92b30d92051c1124007801e000403c82850452003c08087790003003c00380010019001e329800f00020dba001c00f00060004005800726fe0b64a7285e3002a009a003c13f0dc60e1411440038002001c00a8002800f001c0a582d9002e040400782d50e0e4acc0d3934505a20032001c0070016052c16c81850202003c00c87230006178c013c5dd0ca601cc26d82a08007005c080808105b21b8c3728029004e1acc25095b7273a09f4325825f244a322c38b940507c2094440785f710d611b4001802b06760e3c7a3402b9c7a1e5404a4007800e00563288014800f0ad416c8185000e1b5c2ee85e3057601ca003c00f0202001a012ca3101de302a003c00d000e051411480f3046e01b49cd95391965003e16c800b06b604940078015000204fc0a283b1067e00e418081b9005613d41c0802501020acc2f383d50d6e062c32a9399043200f439782db003e087c02786971ece3d947ec8f7b02f23e32027cac313ae0d14546403d803e0cc2012c00f027e0d6c0dc803909b60b64180800b067e000400a812500a6009402781471b12037c417926d00ae179401e405786b6002c0148655273218940e1808880a7002c0128a2e809f30446118c2500930be406884ff0dce0c6c9c58b8d2992) (ReplayFast.packedGroup 6 0xd6c00294d725ea00242f3800b0042186420583c5002627345568a8f07ce2a02009d11b14f2218454f4011800a0acc15780070292005c1ad80010d2a14fc20240038006003e002800d0566001c0a485e7002e0d6c000937d06d2158c40d86950809000e002800d05663e9c003835b0292535c15792f5027e0a5c00485e7002e002c0108001066a0dd4094866705e619cc007821f030e000c32a400f83d2007c7cf833080074bd417c80c328a64c4400780031cfa1bc407480e704a5000e198846d0005003e0e1833108da483401a400d800a001c1ad84d10b32179c006882505ba0a84271833529ae04f40a1808f010a1b8c33392a70066002c00783750022089407e800b0042002434c80b90026541418e80b322362932009c6990016004c43185cb105d004e003800b023a002428382f90042037c00285e706b60004a8290d301521dac053920f005a1bec08685fb256e1952008c009000e00142f3800b06b6087c0c382f90caa17ec28382150df60c7c4168158801f0014003835b09a216642f3800d104a0b74150851709c60cd4a6b813d010a199c9538033002e002c1b0837b2aaa11d400780d9043e061c32a85fb25e615c4063800b00120be4000850704121bec4219207002241cc24a40118012001400589f100262782007c03b04490036002800706b6179c26885990dc61a64953800900024c3c1de85c5070a4df4938814b066a0b7400e80ff190a03ec23e86d10542044c0a88201033a322c28b95170caa02a434b83070c4a0be41af951b2a0a1d740a988510e1a2762004c00f0016001400b80090976003405982eb158652cc006830d001e001c00285e7002e0d6c000876b240e48c43d8864307fa0cac0d48be3052e09aca4b82cf09a215841884009801e001c00285e7002e0d6c00580010022302c004876b246207345d6826b05660062004c00b001e001400b800d00022f4c05b938b00110046007800d000a005c18682eb002253245614011800a005c003835b0066003400782eb061a5324947876b240e48c43d8957b296e190c27a8c5119be2eea007c00d000e00142f38017001600841ad800104de0d0418084e30502003c008841327f6195410c8015043e07cc191811d21a61dac3b792310e9203b404294d70106070c55594b71595005600380050bce002c1ad80012b22211ca6b8149013e0892008c00f000e0004002828106020d04137800d06b600cc2f380170042002c3038619059e55fc0088b5116322c2ca5982710ed62bec9188cdf2af6140459d401182f61dac3b8923110b61f1467c838a801f001c000800505020c042718341001a179c00b802106b602a4a518f550c0e1864167852501622d4459d8b0b0dd24e2c2288501023e1a84057400d800a005c003835b001a0c0400780a90162528c30c89ee801f001400b8007001628c4006834114d60c3c000828104de0bac1ad80330bce003c32a94550bf6181c4f782cf1446275c1fe81e70f6628549188cdf19f22952007c6250c8a001400b8007001628c4006834114d60c3c180851709c60bac2f3835b27f62954280957b0eba48c442887b30e1a0cac34c86a6801b001c0058021000a005c51885e706b6292c05988a50a0a1d743b188510fb2003453586e90a460c3c0078a0507ae018445885fb057e072c32a400f800a005c0058010801b002c00280171462292c05988a50ec61d240a3952514090016003800b06b600141a08147062a00340078a050023292ca668a30801f003c186800d000a001c1ad8315028e0d0401082eb002253245c3401185d60d1a007c0210a4a0034003800506b60c540a3834100162dbc60580cf001e3612006c005028e0d040058011002a1ff45b68cbb062e003200ac2ed004200442928007000a0b4c19c8147068200546278b85045636141ac8b2f0ed6481c14b92310f62546c7d680ff17720bfc56083fd17c2083c1104015861a5322008c005028e0d040088a49299a280a008c00b145d003e3b5876f24621f5c3998505004202cc292800700160d6c0078025086a0f5c1d98085041a109a007ccab05ca09ec00d925e8013002c6068c270a0a0bdc58d80d11a590016002800700160d6c5178c250636002461182f90a0e00340aa952102ae03fc60480a9253a0124608400d801628bc010875d240e0bbc8694009800e002c0108a2f06b60d7410382ef05ea434ca64876b181248c43e28cf918210016003800b00420d6c000802705ee0bac01b8009000a0a5c0a48145027e0cac3d987b524621e2400680c32b22441430a881f0e3a53840fa943725fa0adc04e927106a22154017804701f203a40e3400d800e008401382eb006e0024002829706561ed43a487b1240e04fc0a2814900560d6c1ae8001066e003407a80f11e7a43ac1818ef7018e124c04187ad1e221b2c40d92fd036a0a9c1528a8a801b52cc007400981520cdc0b24005801a001c0138009027a001401082f704f600040088b830186185440f94e1050205d432e817306a203440144011800e009c004813d010a0014010835b066e0c0c00780d1086a028462e400f886a2922006c007004e002409e8143010a001401b800b00420bdc1ad835d09c60bac019827b0002031460e8481073e030c8f983670cee0c0c112800d030e003c19081a50516159c06380ed0e8a1d2490387b521a6)) (q (ReplayFast.packedGroup 3 0x1b443128147003e0cc434b82ed0cea0cac29087b1240e1f74869948913a1000e002800d05663e9c003835b0292535c15792f50016008409f82970012179c000800f066a0b7400185e10022158c2b4931124e2005420286670cbe00642fd840b00260be400d801d00460c341264023a51e1dac90786f4803b276420d89cc8037070c73e86f1092603a40738e3680330014003835b0542139c27284e30bce104c32a959103de085c3204015800e00340a4800306b60014a6b8001001e0cd42f080110ac64c44938801d05ba0a8427384e509c60acc15782970bce1a64331801308261954ac881ef042e4ada009cfa7000e) (q (ReplayFast.packedGroup 1 0xd6c000800307aa0d0ca9340038012001c00285e7002e002c010835b0002003414b8149055e0acca6b92f51f4e000c2ad855706c616642ca84050caa) (ReplayFast.packedGroup 0 0x380050bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30336 : (runProg 6 (evenMask 217) (s30336,get4 s30336 0) p30336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h60 h64 h72 h76 h79 h80 h84 h88 h103 h108 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z7210,(R u1 Z3 1)⟩,⟨Z1160,(R Z5230 u79 79),Z1160,Z1160⟩,⟨Z1962,Z5716,Z1962,Z1962⟩,⟨Z2754,(R Z6630 u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z129 65),(R Z4210 u79 79),(R (R Z7352 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1400,(R Z5341 u84 84),Z1400,Z1400⟩,⟨(R Z2184 u108 108),Z5962,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2986,Z6803,Z2986,Z2986⟩⟩,⟨⟨(R u14 Z465 14),Z4404,(R Z7581 u108 108),(R u14 Z465 14)⟩,⟨(R u93 Z1533 93),Z5444,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6136,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3206 u128 128),Z6948,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z904,(R Z4612 u60 60),Z7735,Z904⟩,⟨Z1800,Z5553,Z1800,Z1800⟩,⟨(R u49 Z2527 49),Z6410,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,Z7085,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7245,(R u65 Z27 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5255 u60 60) u79 79),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u39 Z1989 39),Z5746,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2780,(R (R Z6672 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4243 u60 60) u79 79),(R (R Z7376 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R (R Z1436 u12 12) u60 60),(R Z5363 u84 84),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2229,Z6006,Z2229,Z2229⟩,⟨Z3018,(R (R Z6847 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z533 u12 12),Z4467,Z7599,(R Z533 u12 12)⟩,⟨(R u93 Z1590 93),Z5468,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6192,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3321,Z6988,Z3321,Z3321⟩⟩,⟨⟨Z962,Z4671,(R Z7769 u108 108),Z962⟩,⟨Z1828,Z5591,Z1828,Z1828⟩,⟨Z2575,Z6494,Z2575,Z2575⟩,⟨Z3566,(R (R Z7106 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7274 u108 108),(R u1 Z44 1)⟩,⟨Z1321,(R Z5276 u79 79),Z1321,Z1321⟩,⟨(R u8 Z2045 8),(R Z5780 u60 60),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2839 u103 103),Z6722,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4288 u84 84),Z7497,(R Z296 u72 72)⟩,⟨(R u29 Z1476 29),(R (R Z5387 u60 60) u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨Z3043,(R (R Z6873 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z599 76),Z4531,Z7620,(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5496 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6242,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3359,Z7013,Z3359,Z3359⟩⟩,⟨⟨Z1004,(R Z4726 u60 60),(R (R Z7795 u64 64) u128 128),Z1004⟩,⟨Z1851,(R Z5644 u60 60),Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,Z7140,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3918,Z7321,(R u1 Z91 1)⟩,⟨Z1360,(R (R Z5304 u60 60) u79 79),Z1360,Z1360⟩,⟨Z2140,(R Z5840 u60 60),Z2140,Z2140⟩,⟨(R u113 Z2933 113),Z6755,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4343,Z7534,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1498 93),Z5424,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6096,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3102 u108 108),Z6903,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4565,(R Z7705 u108 108),(R (R Z747 u13 13) u16 16)⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6288,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z7047,Z3454,Z3454⟩⟩,⟨⟨Z1114,(R Z5211 u79 79),(R (R (R Z7822 u64 64) u108 108) u128 128),Z1114⟩,⟨(R u109 Z1917 109),(R Z5677 u60 60),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2662,Z6580,Z2662,Z2662⟩,⟨Z3684,Z7174,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3759,Z7219,(R u1 Z10 1)⟩,⟨(R Z1173 u24 24),(R Z5236 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1968,(R Z5722 u60 60),Z1968,Z1968⟩,⟨(R u120 Z2764 120),(R Z6644 u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u8 Z148 8),(R Z4216 u79 79),Z7358,(R u8 Z148 8)⟩,⟨Z1406,(R Z5347 u84 84),Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z5974,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2990,Z6810,Z2990,Z2990⟩⟩,⟨⟨(R Z483 u12 12),Z4426,(R (R Z7587 u64 64) u128 128),(R Z483 u12 12)⟩,⟨(R u29 Z1554 29),(R Z5451 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6148,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),Z6956,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z926,Z4619,(R Z7741 u108 108),Z926⟩,⟨Z1815,Z5558,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6418,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3512,Z7091,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R Z7250 u108 108),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),(R Z5259 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2001 39),Z5754,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2802,(R (R Z6688 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z247,(R Z4251 u79 79),(R Z7380 u108 108),Z247⟩,⟨Z1443,(R (R Z5370 u60 60) u84 84),Z1443,Z1443⟩,⟨Z2233,Z6016,Z2233,Z2233⟩,⟨Z3028,Z6853,Z3028,Z3028⟩⟩,⟨⟨(R Z537 u12 12),Z4486,Z7603,(R Z537 u12 12)⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6204,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3326,(R Z6994 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z983 u84 84),Z4686,Z7774,(R Z983 u84 84)⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6502,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3585,(R Z7121 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7280,(R u65 Z64 65)⟩,⟨Z1330,(R (R Z5282 u60 60) u79 79),Z1330,Z1330⟩,⟨(R u120 Z2070 120),(R Z5787 u60 60),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6726,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4295 u84 84),Z7513,(R u8 Z302 8)⟩,⟨(R u93 Z1486 93),(R (R Z5400 u60 60) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6066,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3047,Z6884,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4536,(R Z7690 u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z6254,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,(R Z7017 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5195 u79 79) u84 84),(R Z7800 u108 108),(R u29 Z1044 29)⟩,⟨Z1860,Z5653,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6546,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,(R Z7145 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3963 u60 60),(R Z7325 u108 108),(R u1 Z101 1)⟩,⟨Z1370,(R (R Z5311 u60 60) u79 79),Z1370,Z1370⟩,⟨Z2151,(R Z5851 u60 60),Z2151,Z2151⟩,⟨Z2952,Z6769,Z2952,Z2952⟩⟩,⟨⟨(R u8 Z360 8),Z4352,(R (R Z7538 u64 64) u128 128),(R u8 Z360 8)⟩,⟨(R u29 Z1502 29),Z5429,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6108,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6909,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80),(R Z4578 u60 60),(R Z7712 u108 108),(R u80 (R (R (R Z827 u72 72) u78 78) u79 79) 80)⟩,⟨Z1753,Z5536,Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z6359,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z7055,Z3460,Z3460⟩⟩,⟨⟨(R Z1119 u24 24),(R Z5216 u79 79),(R (R (R Z7831 u64 64) u108 108) u128 128),(R Z1119 u24 24)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R Z2678 u84 84),Z6596,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3710,Z7179,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,Z7223,(R u65 Z19 65)⟩,⟨(R u88 Z1180 88),(R Z5242 u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1973,(R Z5735 u60 60),Z1973,Z1973⟩,⟨(R u120 Z2772 120),(R (R (R Z6652 u64 64) u108 108) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4226 u79 79),(R Z7363 u108 108),(R u76 Z182 76)⟩,⟨Z1410,(R Z5353 u84 84),Z1410,Z1410⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨Z2995,(R (R Z6817 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z501 76),Z4444,Z7591,(R u76 Z501 76)⟩,⟨(R u29 Z1564 29),Z5457,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3259 u128 128),Z6963,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4654,(R Z7748 u108 108),(R Z933 u84 84)⟩,⟨Z1820,Z5572,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6426,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3527,Z7097,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7258 u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1286 93),(R Z5266 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2031 39),Z5759,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2809 u56 56),(R (R Z6708 u64 64) u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z4262 u84 84),Z7386,(R u14 (R u8 Z261 8) 14)⟩,⟨(R u76 Z1451 76),(R Z5375 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2237 u108 108),Z6024,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3032,Z6857,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z548 76),Z4510,Z7607,(R u76 Z548 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5479,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2420 109),Z6216,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R (R Z7000 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z988,(R Z4700 u60 60),(R Z7779 u108 108),Z988⟩,⟨Z1836,Z5612,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6512,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,Z7128,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7307,(R u65 Z68 65)⟩,⟨Z1352,(R Z5293 u79 79),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z5800,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6735,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z4310 u84 84),(R (R Z7521 u64 64) u128 128),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u93 Z1490 93),(R (R Z5409 u60 60) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),(R Z6074 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3051,Z6890,Z3051,Z3051⟩⟩,⟨⟨(R u14 Z689 14),Z4547,Z7694,(R u14 Z689 14)⟩,⟨Z1723,Z5508,Z1723,Z1723⟩,⟨(R u49 Z2498 49),(R Z6268 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3418,(R (R Z7026 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5199 u79 79) u84 84),Z7805,(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),(R Z5660 u60 60),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6560,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3651,(R Z7152 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4196 u79 79),Z7330,(R u65 Z115 65)⟩,⟨Z1383,(R Z5317 u84 84),Z1383,Z1383⟩,⟨Z2158,Z5856,Z2158,Z2158⟩,⟨Z2973,Z6773,Z2973,Z2973⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4366,(R (R (R Z7551 u64 64) u108 108) u128 128),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5434,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2326 109),Z6119,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6919,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4595,(R (R (R Z7717 u64 64) u108 108) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,Z5541,Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z6374 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z7061 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u88 Z1132 88),(R Z5221 u79 79),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1946,Z5701,Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z6606,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3725,Z7183,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7241 u108 108),(R u65 Z23 65)⟩,⟨(R u88 Z1184 88),(R Z5248 u79 79),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1980 39),Z5741,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2776 120),Z6662,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4235 u79 79),(R (R Z7369 u64 64) u128 128),(R u1 Z201 1)⟩,⟨Z1414,(R Z5358 u84 84),Z1414,Z1414⟩,⟨Z2210,Z5998,Z2210,Z2210⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩,⟨⟨Z525,Z4452,Z7595,Z525⟩,⟨(R u29 Z1568 29),Z5462,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6178,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,Z6983,Z3317,Z3317⟩⟩,⟨⟨Z953,(R Z4663 u60 60),Z7756,Z953⟩,⟨Z1824,(R Z5578 u60 60),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6438,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,Z7101,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,Z7266,(R u1 Z40 1)⟩,⟨Z1304,(R Z5271 u79 79),Z1304,Z1304⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5774,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 Z2820 120),Z6717,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z283,(R Z4276 u84 84),Z7492,Z283⟩,⟨(R u29 Z1468 29),(R Z5380 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z6032,Z2241,Z2241⟩,⟨Z3037,(R Z6867 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z593 76),Z4519,(R (R Z7611 u64 64) u128 128),(R u76 Z593 76)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5491 u60 60),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R Z2457 u16 16),Z6226,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3341,Z7005,Z3341,Z3341⟩⟩,⟨⟨Z997,Z4706,Z7784,Z997⟩,⟨Z1845,(R Z5622 u60 60),Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6524,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R (R Z7136 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3884,(R Z7313 u108 108),Z87⟩,⟨Z1356,(R Z5298 u79 79),Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5810,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6742,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4326,Z7526,(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1494 93),(R (R Z5416 u60 60) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3093,(R Z6894 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4555,Z7699,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1734,Z5521,Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z6280,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3428,Z7040,Z3428,Z3428⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5207 u79 79) u84 84),(R (R Z7817 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5667,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6568 u64 64) u128 128),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3675,(R (R (R Z7157 u64 64) u108 108) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4202 u79 79),(R Z7346 u108 108),(R u65 Z125 65)⟩,⟨Z1393,(R Z5326 u84 84),Z1393,Z1393⟩,⟨Z2179,Z5954,Z2179,Z2179⟩,⟨Z2979,Z6795,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z414 1),Z4379,(R (R Z7556 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5440 u60 60),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2331 45),Z6130,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3182 u64 64),(R Z6925 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,(R (R Z7729 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1770 39),Z5546,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2523 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,Z7066,Z3493,Z3493⟩⟩,⟨⟨(R u88 Z1137 88),(R Z5225 u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1951,Z5711,Z1951,Z1951⟩,⟨Z2731,Z6620,Z2731,Z2731⟩,⟨Z3732,Z7205,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7216,(R u1 Z5 1)⟩,⟨Z1167,(R (R Z5232 u60 60) u79 79),Z1167,Z1167⟩,⟨Z1963,Z5718,Z1963,Z1963⟩,⟨(R Z2757 u56 56),(R Z6632 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4211 u79 79),Z7353,(R u65 Z130 65)⟩,⟨Z1401,(R Z5342 u84 84),Z1401,Z1401⟩,⟨(R Z2185 u108 108),Z5964,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2987,(R (R Z6805 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u14 Z466 14),Z4414,Z7582,(R u14 Z466 14)⟩,⟨(R u93 Z1535 93),Z5445,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6138,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),Z6949,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z906,Z4614,Z7738,Z906⟩,⟨(R Z1812 u103 103),Z5554,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z6412,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,Z7086,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R (R Z7247 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5256 u79 79),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u39 Z1993 39),(R Z5750 u60 60),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2785,Z6676,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),(R Z4246 u79 79),(R Z7377 u108 108),(R u65 Z227 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5364 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2230,Z6008,Z2230,Z2230⟩,⟨(R Z3021 u60 60),Z6848,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4470,Z7600,(R Z534 u12 12)⟩,⟨(R u93 Z1592 93),(R Z5470 u60 60),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6194,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3323,(R (R Z6991 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z979,Z4672,Z7770,Z979⟩,⟨Z1829,Z5593,Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6496,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,Z7118,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7275 u108 108),(R u1 Z45 1)⟩,⟨Z1322,(R Z5278 u79 79),Z1322,Z1322⟩,⟨(R u8 Z2048 8),Z5781,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2867 120),Z6723,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4292 u84 84),Z7498,(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5388 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2263 u60 60),Z6060,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3044,Z6879,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4533,(R (R Z7622 u64 64) u128 128),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2470 80),Z6244,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3361,Z7014,Z3361,Z3361⟩⟩,⟨⟨Z1005,Z4730,(R Z7797 u108 108),Z1005⟩,⟨Z1854,Z5645,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6540,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3637,Z7141,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,Z7322,(R u1 Z92 1)⟩,⟨Z1366,(R Z5305 u79 79),Z1366,Z1366⟩,⟨Z2146,(R Z5844 u60 60),Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R Z6757 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4345,Z7535,(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1499 93),Z5425,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6904,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4566,Z7706,(R (R Z748 u13 13) u16 16)⟩,⟨Z1750,Z5531,Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,Z7048,Z3455,Z3455⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5212 u79 79),(R Z7823 u108 108),(R Z1116 u24 24)⟩,⟨(R Z1920 u103 103),Z5678,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2665 120),Z6584,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3688,Z7175,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R Z7220 u108 108),(R u1 Z11 1)⟩,⟨(R u88 Z1175 88),(R Z5237 u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨Z2768,(R Z6648 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z160 8),(R Z4218 u79 79),Z7360,(R u8 Z160 8)⟩,⟨Z1407,(R (R Z5349 u60 60) u84 84),Z1407,Z1407⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨Z2991,(R Z6811 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z488 76),Z4430,Z7588,(R u76 Z488 76)⟩,⟨(R u29 Z1555 29),Z5452,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6152,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z6957,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4620,Z7742,(R Z930 u84 84)⟩,⟨(R Z1817 u103 103),Z5566,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6420,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3517,Z7093,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,Z7251,(R u65 Z32 65)⟩,⟨(R u29 Z1266 29),(R Z5261 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2002 39),Z5755,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2803 39),Z6692,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R Z4254 u84 84),(R (R (R Z7382 u64 64) u108 108) u128 128),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u76 Z1445 76),(R Z5371 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2234,Z6018,Z2234,Z2234⟩,⟨Z3029,Z6854,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z541 76),Z4495,(R (R Z7604 u64 64) u128 128),(R u76 Z541 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5475,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2398 45),(R Z6208 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3327,Z6995,Z3327,Z3327⟩⟩,⟨⟨(R Z984 u84 84),Z4689,(R (R Z7775 u64 64) u128 128),(R Z984 u84 84)⟩,⟨Z1833,(R Z5605 u60 60),Z1833,Z1833⟩,⟨(R u49 Z2586 49),(R Z6506 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3589,Z7122,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R (R Z7282 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1342,(R Z5283 u79 79),Z1342,Z1342⟩,⟨(R u120 Z2073 120),Z5788,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6729,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z4296 u84 84),(R Z7515 u108 108),(R u39 (R u8 Z304 8) 39)⟩,⟨(R u93 Z1487 93),(R Z5401 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z6068,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3048,Z6885,Z3048,Z3048⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4542 u60 60),Z7691,(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5502,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),Z6256,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3412,(R Z7018 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5196 u79 79) u84 84),(R Z7801 u108 108),(R u29 Z1057 29)⟩,⟨Z1863,Z5654,Z1863,Z1863⟩,⟨Z2628,Z6548,Z2628,Z2628⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4190 u79 79) u84 84),Z7326,(R u1 Z102 1)⟩,⟨Z1374,(R Z5312 u79 79),Z1374,Z1374⟩,⟨Z2152,Z5852,Z2152,Z2152⟩,⟨Z2963,Z6770,Z2963,Z2963⟩⟩,⟨⟨(R u8 Z366 8),(R Z4358 u60 60),(R (R Z7545 u64 64) u128 128),(R u8 Z366 8)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5430,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2323 109),Z6114,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6911,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z830,(R Z4579 u60 60),(R Z7714 u108 108),Z830⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7058,Z3462,Z3462⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5217 u79 79),(R (R Z7841 u64 64) u128 128),(R Z1121 u24 24)⟩,⟨Z1937,(R Z5695 u60 60),Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3715,Z7180,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z7238,(R u65 Z20 65)⟩,⟨(R u88 Z1181 88),(R (R Z5244 u60 60) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1974,Z5736,Z1974,Z1974⟩,⟨(R u120 Z2773 120),Z6656,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4227 u79 79),Z7364,(R (R Z190 u72 72) u84 84)⟩,⟨Z1411,(R Z5354 u84 84),Z1411,Z1411⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨Z2996,Z6831,Z2996,Z2996⟩⟩,⟨⟨(R Z510 u78 78),Z4446,Z7592,(R Z510 u78 78)⟩,⟨(R u29 Z1565 29),Z5458,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3260 u128 128),Z6965,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z934,Z4655,(R Z7749 u108 108),Z934⟩,⟨Z1821,(R Z5574 u60 60),Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6428,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3528,Z7098,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,Z7259,(R u1 Z37 1)⟩,⟨(R u93 Z1287 93),(R Z5267 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2032 39),Z5768,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2815 120),(R (R Z6712 u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R Z4267 u84 84),Z7395,(R u14 (R u8 Z262 8) 14)⟩,⟨(R u76 Z1455 76),(R Z5376 u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2238 u108 108),(R (R Z6026 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3033,Z6861,Z3033,Z3033⟩⟩,⟨⟨Z554,Z4514,Z7608,Z554⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5480,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2435,Z6220,Z2435,Z2435⟩,⟨Z3335,Z7001,Z3335,Z3335⟩⟩,⟨⟨Z991,Z4702,(R Z7780 u108 108),Z991⟩,⟨Z1837,(R Z5614 u60 60),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6516,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3615,(R Z7130 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7309,(R u65 Z69 65)⟩,⟨Z1353,(R (R Z5295 u60 60) u79 79),Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z5806,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6737,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4316,Z7522,(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1491 93),(R Z5410 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R Z6076 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,Z6891,Z3080,Z3080⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4550,Z7695,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1729,Z5510,Z1729,Z1729⟩,⟨(R u49 Z2502 49),Z6270,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3422,(R (R Z7035 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5203 u79 79) u84 84),Z7806,(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),Z5661,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6562,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3656,(R Z7153 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4198 u79 79),(R (R Z7331 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1389,(R Z5318 u84 84),Z1389,Z1389⟩,⟨Z2159,(R Z5861 u60 60),Z2159,Z2159⟩,⟨Z2975,Z6775,Z2975,Z2975⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4374,Z7552,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u29 Z1507 29),Z5436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z6922,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,Z7720,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1762,Z5542,Z1762,Z1762⟩,⟨(R u113 Z2520 113),Z6378,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3467,Z7062,Z3467,Z3467⟩⟩,⟨⟨(R u88 Z1133 88),(R Z5222 u79 79),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1947,(R Z5705 u60 60),Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6608,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3726,Z7185,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7242,(R u65 Z24 65)⟩,⟨Z1200,(R Z5249 u79 79),Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z5742,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2777,Z6664,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z207 1),(R Z4236 u79 79),(R Z7370 u108 108),(R u1 Z207 1)⟩,⟨Z1415,(R (R Z5360 u60 60) u84 84),Z1415,Z1415⟩,⟨Z2211,Z6000,Z2211,Z2211⟩,⟨Z3011,Z6840,Z3011,Z3011⟩⟩,⟨⟨Z529,(R Z4458 u60 60),(R (R Z7596 u64 64) u128 128),Z529⟩,⟨(R u29 Z1569 29),Z5463,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6182,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3318,Z6984,Z3318,Z3318⟩⟩,⟨⟨Z954,(R Z4664 u60 60),(R (R Z7758 u64 64) u128 128),Z954⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6440,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3538,Z7102,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3856,Z7267,(R u1 Z41 1)⟩,⟨Z1307,(R Z5272 u79 79),Z1307,Z1307⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z5776 u60 60),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 Z2822 120),Z6718,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z292,(R Z4278 u84 84),Z7493,Z292⟩,⟨(R u29 Z1470 29),(R Z5381 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z6034,Z2243,Z2243⟩,⟨Z3038,(R (R (R Z6868 u64 64) u108 108) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z594 76),Z4526,(R Z7612 u108 108),(R u76 Z594 76)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5492,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6228,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3351,(R (R Z7008 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z998,Z4707,Z7785,Z998⟩,⟨Z1847,Z5623,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6528,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,Z7137,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7314,Z88⟩,⟨Z1357,(R (R Z5300 u60 60) u79 79),Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R Z5814 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2902 49),Z6746,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4332,Z7527,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1495 93),Z5418,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6090,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6895,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z741,Z4556,Z7702,Z741⟩,⟨Z1735,Z5522,Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6282,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩,⟨⟨Z1091,(R Z5208 u79 79),(R Z7819 u108 108),Z1091⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5669 u60 60),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6572,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3679,Z7161,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4203 u79 79),Z7347,(R u65 Z126 65)⟩,⟨Z1394,(R Z5330 u84 84),Z1394,Z1394⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨Z2983,Z6797,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z447 65),Z4387,Z7578,(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6132,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3183,Z6926,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4603,(R (R Z7731 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1772 39),(R Z5548 u60 60),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2524 49),Z6406,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R (R Z7067 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1140,(R Z5226 u79 79),Z1140,Z1140⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨Z2734,Z6624,Z2734,Z2734⟩,⟨Z3733,Z7206,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7217,(R u1 Z7 1)⟩,⟨(R Z1169 u24 24),(R Z5233 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1966,Z5719,Z1966,Z1966⟩,⟨(R u120 Z2762 120),(R Z6636 u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z141,(R Z4214 u79 79),Z7356,Z141⟩,⟨Z1403,(R Z5343 u84 84),Z1403,Z1403⟩,⟨(R Z2186 u108 108),Z5966,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2988,Z6807,Z2988,Z2988⟩⟩,⟨⟨(R u14 Z476 14),Z4418,Z7584,(R u14 Z476 14)⟩,⟨(R Z1552 u78 78),Z5447,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6142 u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3208 u128 128),Z6950,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z907,Z4615,Z7739,Z907⟩,⟨(R Z1813 u103 103),(R Z5556 u60 60),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6414,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,(R Z7088 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,Z7248,(R u65 Z29 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5257 u79 79),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u39 Z1996 39),(R Z5751 u60 60),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4247 u79 79),(R Z7378 u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5366 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2231,Z6012,Z2231,Z2231⟩,⟨(R Z3023 u60 60),(R Z6849 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z535 u12 12),Z4471,Z7601,(R Z535 u12 12)⟩,⟨(R u93 Z1594 93),Z5471,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),Z6196,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3324,Z6992,Z3324,Z3324⟩⟩,⟨⟨Z980,Z4675,Z7772,Z980⟩,⟨Z1830,Z5598,Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6498,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3581,Z7119,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R (R (R Z7277 u64 64) u108 108) u128 128),(R u65 Z62 65)⟩,⟨Z1323,(R Z5279 u79 79),Z1323,Z1323⟩,⟨Z2067,Z5782,Z2067,Z2067⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6724 u108 108),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4293 u84 84),(R (R Z7500 u64 64) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1484 93),(R Z5397 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6062,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3045,(R (R Z6880 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4534,Z7688,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5498,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2476 80),Z6250,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3392,(R (R Z7015 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z1009,(R (R Z5193 u79 79) u84 84),(R Z7798 u108 108),Z1009⟩,⟨Z1856,(R Z5650 u60 60),Z1856,Z1856⟩,⟨(R u113 Z2615 113),(R Z6542 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,Z7143,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3923,Z7323,(R u1 Z99 1)⟩,⟨Z1368,(R Z5306 u79 79),Z1368,Z1368⟩,⟨Z2149,Z5845,Z2149,Z2149⟩,⟨Z2942,Z6758,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z354 8),Z4350,Z7536,(R u8 Z354 8)⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6906,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z750 u13 13),Z4571,Z7709,(R Z750 u13 13)⟩,⟨Z1751,Z5532,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,(R (R Z7052 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z1117 u24 24),(R Z5213 u79 79),(R (R (R Z7829 u64 64) u108 108) u128 128),(R Z1117 u24 24)⟩,⟨Z1924,(R Z5690 u60 60),Z1924,Z1924⟩,⟨(R u120 Z2666 120),Z6588,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3707,Z7177,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z7221,(R u1 Z16 1)⟩,⟨(R u88 Z1177 88),(R Z5238 u79 79),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1971,Z5724,Z1971,Z1971⟩,⟨Z2770,(R (R (R Z6650 u64 64) u108 108) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z165 u12 12),(R Z4219 u79 79),(R (R Z7361 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1408,(R Z5350 u84 84),Z1408,Z1408⟩,⟨Z2193,Z5980,Z2193,Z2193⟩,⟨Z2993,Z6812,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z489 76),Z4434,Z7589,(R u76 Z489 76)⟩,⟨(R u29 Z1556 29),Z5454,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6158,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z6960,Z3237,Z3237⟩⟩,⟨⟨(R Z931 u84 84),Z4649,Z7745,(R Z931 u84 84)⟩,⟨Z1818,Z5567,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6422 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,(R (R Z7094 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z7252,(R u65 Z34 65)⟩,⟨(R u29 Z1267 29),(R Z5262 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2003 39),Z5756,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u39 Z2804 39),Z6696,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4256 u84 84),Z7383,(R u14 Z255 14)⟩,⟨Z1446,(R Z5372 u84 84),Z1446,Z1446⟩,⟨Z2235,Z6020,Z2235,Z2235⟩,⟨Z3030,(R (R Z6855 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z542 76),(R Z4502 u60 60),(R Z7605 u108 108),(R u76 Z542 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5476,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6210,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,Z6996,Z3328,Z3328⟩⟩,⟨⟨(R Z985 u84 84),Z4690,(R Z7776 u108 108),(R Z985 u84 84)⟩,⟨Z1834,Z5606,Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R Z6508 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3591,Z7123,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7284,(R u65 Z66 65)⟩,⟨Z1347,(R Z5284 u79 79),Z1347,Z1347⟩,⟨(R (R Z2078 u72 72) u103 103),Z5797,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2878 120),Z6732,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4302 u60 60) u84 84),Z7516,(R u8 Z305 8)⟩,⟨(R u93 Z1488 93),(R Z5403 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6070,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3049,Z6887,Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4543 u60 60),Z7692,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5506 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),Z6260,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3413,(R (R (R Z7021 u64 64) u108 108) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z1065,(R (R Z5197 u79 79) u84 84),(R (R (R Z7802 u64 64) u108 108) u128 128),Z1065⟩,⟨(R Z1865 u108 108),Z5656,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2638,Z6552,Z2638,Z2638⟩,⟨Z3647,Z7150,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4191 u79 79) u84 84),Z7327,(R u1 Z103 1)⟩,⟨Z1380,(R Z5314 u84 84),Z1380,Z1380⟩,⟨Z2156,(R Z5854 u60 60),Z2156,Z2156⟩,⟨Z2965,Z6771,Z2965,Z2965⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4360 u60 60),(R Z7546 u108 108),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u29 Z1504 29),Z5432,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6115,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6912,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4583,(R Z7715 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R Z5539 u60 60),Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,Z7059,Z3463,Z3463⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z5219 u60 60) u79 79),(R (R Z7848 u64 64) u128 128),(R u88 Z1122 88)⟩,⟨Z1940,(R Z5699 u60 60),Z1940,Z1940⟩,⟨(R u49 Z2688 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3716,(R Z7181 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,Z7239,(R u65 Z21 65)⟩,⟨(R u88 Z1182 88),(R Z5245 u79 79),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1975,Z5737,Z1975,Z1975⟩,⟨(R u120 Z2774 120),Z6658,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z194,(R Z4229 u79 79),Z7365,Z194⟩,⟨Z1412,(R Z5356 u84 84),Z1412,Z1412⟩,⟨Z2205,Z5992,Z2205,Z2205⟩,⟨Z2997,Z6833,Z2997,Z2997⟩⟩,⟨⟨Z512,Z4450,Z7593,Z512⟩,⟨(R u29 Z1566 29),Z5459,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2381 u78 78),Z6170,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3261 u128 128),Z6969,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z936,Z4656,(R Z7751 u108 108),Z936⟩,⟨Z1822,Z5575,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6432,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3531,Z7099,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,Z7262,(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),(R Z5268 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5769,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2817 120),Z6713,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4270 u84 84),Z7490,(R u8 Z263 8)⟩,⟨(R u76 Z1458 76),(R Z5377 u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R Z2239 u108 108),(R (R Z6028 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3034,(R (R Z6862 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R Z564 u79 79),Z4515,Z7609,(R Z564 u79 79)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5488,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2440,Z6222,Z2440,Z2440⟩,⟨Z3337,(R Z7002 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z992,Z4703,(R (R (R Z7781 u64 64) u108 108) u128 128),Z992⟩,⟨Z1838,Z5615,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6518,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3617,Z7131,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7310,(R u65 Z70 65)⟩,⟨Z1354,(R Z5296 u79 79),Z1354,Z1354⟩,⟨(R u109 Z2115 109),(R Z5808 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6738,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u39 Z315 39),Z4318,(R Z7524 u108 108),(R u39 Z315 39)⟩,⟨(R u93 Z1492 93),(R Z5411 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6078,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3082,Z6892,Z3082,Z3082⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4551,(R (R Z7696 u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1730,Z5511,Z1730,Z1730⟩,⟨(R u49 Z2505 49),Z6272,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3424,Z7037,Z3424,Z3424⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5205 u60 60) u79 79) u84 84),(R (R Z7807 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),Z5662,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2651 u56 56),Z6564,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3671,(R Z7154 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4199 u79 79),Z7343,(R u65 Z117 65)⟩,⟨Z1390,(R Z5322 u84 84),Z1390,Z1390⟩,⟨Z2170,(R Z5866 u60 60),Z2170,Z2170⟩,⟨Z2976,(R (R Z6778 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4375,Z7554,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5437,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2329,Z6126,Z2329,Z2329⟩,⟨(R Z3180 u64 64),Z6923,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4597,(R (R Z7722 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,Z5544,Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z6386,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,Z7064,Z3488,Z3488⟩⟩,⟨⟨(R u88 Z1134 88),(R Z5223 u79 79),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1948,Z5708,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6612,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3729,Z7202,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,Z7243,(R u65 Z25 65)⟩,⟨(R u88 Z1229 88),(R Z5251 u79 79),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1984 39),(R Z5744 u60 60),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2778,Z6666,Z2778,Z2778⟩⟩,⟨⟨(R Z218 u13 13),(R (R Z4241 u60 60) u79 79),Z7371,(R Z218 u13 13)⟩,⟨Z1418,(R Z5361 u84 84),Z1418,Z1418⟩,⟨Z2212,(R Z6002 u108 108),Z2212,Z2212⟩,⟨Z3012,(R Z6841 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z530,Z4462,Z7597,Z530⟩,⟨(R u93 Z1580 93),Z5464,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z6184,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z6986,Z3319,Z3319⟩⟩,⟨⟨Z959,Z4666,Z7760,Z959⟩,⟨Z1826,Z5580,Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z6444,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3540,Z7103,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7269,(R u1 Z42 1)⟩,⟨Z1315,(R (R Z5274 u60 60) u79 79),Z1315,Z1315⟩,⟨Z2041,Z5777,Z2041,Z2041⟩,⟨Z2828,Z6720,Z2828,Z2828⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4280 u84 84),(R Z7494 u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1472 29),(R Z5383 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2244,Z6036,Z2244,Z2244⟩,⟨Z3041,Z6871,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4527,(R Z7614 u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1659,Z5493,Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6232 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3355,(R Z7009 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z999,(R Z4722 u60 60),(R (R Z7786 u64 64) u128 128),Z999⟩,⟨Z1848,(R Z5635 u60 60),Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,(R Z7138 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7317,(R u1 Z89 1)⟩,⟨Z1358,(R Z5301 u79 79),Z1358,Z1358⟩,⟨Z2133,(R Z5815 u60 60),Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4334,(R Z7532 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1496 93),Z5419,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4561,Z7703,(R (R Z745 u13 13) u16 16)⟩,⟨Z1736,Z5523,Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6284,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z7044,Z3451,Z3451⟩⟩,⟨⟨Z1095,(R Z5209 u79 79),(R Z7820 u108 108),Z1095⟩,⟨(R u109 Z1905 109),Z5673,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2659 120),(R Z6576 u108 108),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3680,(R (R Z7162 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4206 u79 79),Z7350,(R u65 Z127 65)⟩,⟨Z1395,(R Z5335 u84 84),Z1395,Z1395⟩,⟨Z2182,Z5958,Z2182,Z2182⟩,⟨Z2984,(R Z6799 u108 108),Z2984,Z2984⟩⟩,⟨⟨Z455,Z4394,Z7579,Z455⟩,⟨(R u93 Z1530 93),Z5442,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6134,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3202,Z6928,Z3202,Z3202⟩⟩,⟨⟨Z883,Z4604,Z7733,Z883⟩,⟨Z1789,Z5549,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6407,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,Z7082,Z3496,Z3496⟩⟩,⟨⟨Z1146,(R Z5228 u79 79),Z1146,Z1146⟩,⟨Z1957,(R Z5714 u60 60),Z1957,Z1957⟩,⟨Z2743,(R (R Z6626 u64 64) u128 128),Z2743,Z2743⟩,⟨Z3735,(R Z7208 u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,Z7218,(R u1 Z9 1)⟩,⟨(R Z1172 u24 24),(R Z5234 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,Z5720,Z1967,Z1967⟩,⟨(R u120 Z2763 120),(R Z6640 u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u8 Z147 8),(R Z4215 u79 79),Z7357,(R u8 Z147 8)⟩,⟨Z1404,(R Z5345 u84 84),Z1404,Z1404⟩,⟨Z2187,Z5968,Z2187,Z2187⟩,⟨Z2989,Z6809,Z2989,Z2989⟩⟩,⟨⟨(R u14 Z478 14),Z4422,Z7585,(R u14 Z478 14)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6146,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3229,Z6954,Z3229,Z3229⟩⟩,⟨⟨Z908,Z4618,(R (R Z7740 u64 64) u128 128),Z908⟩,⟨(R Z1814 u103 103),Z5557,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z6416,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,Z7089,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,Z7249,(R u65 Z30 65)⟩,⟨Z1254,(R Z5258 u79 79),Z1254,Z1254⟩,⟨(R u39 Z1999 39),Z5752,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u39 Z2801 39),(R (R Z6686 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z244,(R Z4250 u79 79),(R Z7379 u108 108),Z244⟩,⟨(R u76 Z1442 76),(R Z5368 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2232,Z6014,Z2232,Z2232⟩,⟨Z3026,Z6850,Z3026,Z3026⟩⟩,⟨⟨(R Z536 u12 12),Z4474,Z7602,(R Z536 u12 12)⟩,⟨(R Z1604 u79 79),Z5472,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6200,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3325,Z6993,Z3325,Z3325⟩⟩,⟨⟨Z982,(R Z4682 u60 60),Z7773,Z982⟩,⟨Z1831,Z5599,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6500,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3582,Z7120,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,Z7278,(R u65 Z63 65)⟩,⟨Z1327,(R Z5280 u79 79),Z1327,Z1327⟩,⟨(R u120 Z2068 120),(R Z5786 u60 60),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2872 120),Z6725,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z300,(R Z4294 u84 84),Z7512,Z300⟩,⟨(R u93 Z1485 93),(R Z5398 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6064,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3046,(R (R Z6882 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z605 76),Z4535,Z7689,(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5500 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6252,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3393,(R Z7016 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z5194 u79 79) u84 84),(R Z7799 u108 108),(R Z1014 u24 24)⟩,⟨Z1857,(R Z5651 u60 60),Z1857,Z1857⟩,⟨(R u113 Z2616 113),(R Z6544 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,(R (R Z7144 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3947,Z7324,(R u1 Z100 1)⟩,⟨Z1369,(R (R Z5310 u60 60) u79 79),Z1369,Z1369⟩,⟨Z2150,(R Z5850 u60 60),Z2150,Z2150⟩,⟨Z2946,Z6766,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z357 8),Z4351,Z7537,(R u8 Z357 8)⟩,⟨(R u29 Z1501 29),(R Z5428 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6102,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6907,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4572,(R (R Z7711 u64 64) u128 128),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1752,Z5533,Z1752,Z1752⟩,⟨(R u113 Z2514 113),Z6358,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3458,Z7054,Z3458,Z3458⟩⟩,⟨⟨(R Z1118 u24 24),(R Z5215 u79 79),(R Z7830 u108 108),(R Z1118 u24 24)⟩,⟨Z1927,Z5691,Z1927,Z1927⟩,⟨(R u120 Z2671 120),Z6592,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3708,Z7178,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7222,(R u1 Z18 1)⟩,⟨(R u88 Z1179 88),(R Z5240 u79 79),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1972,Z5732,Z1972,Z1972⟩,⟨(R u120 Z2771 120),(R (R (R Z6651 u64 64) u108 108) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4220 u79 79),Z7362,(R u76 Z176 76)⟩,⟨Z1409,(R Z5352 u84 84),Z1409,Z1409⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨Z2994,Z6815,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z499 76),Z4442,(R Z7590 u108 108),(R u76 Z499 76)⟩,⟨(R u29 Z1557 29),Z5455,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z6160,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3258 u128 128),Z6961,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4652,(R (R Z7747 u64 64) u128 128),(R Z932 u84 84)⟩,⟨Z1819,Z5571,Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R Z6424 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3524,Z7096,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7253,Z35⟩,⟨(R u93 Z1281 93),(R (R Z5265 u60 60) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R Z5758 u60 60),Z2030,Z2030⟩,⟨(R u39 Z2807 39),(R (R Z6700 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),(R Z4260 u84 84),Z7385,(R u14 (R u8 Z258 8) 14)⟩,⟨(R u76 Z1449 76),(R Z5373 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2236 u108 108),Z6022,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3031,(R Z6856 u108 108),Z3031,Z3031⟩⟩,⟨⟨(R u76 Z547 76),Z4506,Z7606,(R u76 Z547 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5478 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z6212,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3331,Z6997,Z3331,Z3331⟩⟩,⟨⟨(R Z986 u84 84),(R Z4699 u60 60),(R Z7778 u108 108),(R Z986 u84 84)⟩,⟨Z1835,Z5608,Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z6510,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R (R Z7127 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R (R Z7291 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1348,(R Z5292 u79 79),Z1348,Z1348⟩,⟨Z2083,(R Z5799 u60 60),Z2083,Z2083⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6734,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4306 u84 84),Z7519,(R u8 Z308 8)⟩,⟨(R u93 Z1489 93),(R (R Z5405 u60 60) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z6072,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3050,Z6888,Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4546,Z7693,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R Z5507 u60 60),Z1712,Z1712⟩,⟨(R u49 Z2497 49),(R Z6266 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5198 u79 79) u84 84),Z7804,(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),Z5658,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2644,Z6556,Z2644,Z2644⟩,⟨Z3649,(R (R Z7151 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4195 u79 79),Z7328,(R u1 Z104 1)⟩,⟨Z1381,(R Z5316 u84 84),Z1381,Z1381⟩,⟨Z2157,Z5855,Z2157,Z2157⟩,⟨(R Z2970 u60 60),(R Z6772 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4362,(R Z7550 u108 108),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1505 29),Z5433,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6118,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6913,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4584,(R Z7716 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,Z5540,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6368,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,Z7060,Z3464,Z3464⟩⟩,⟨⟨(R u88 Z1124 88),(R Z5220 u79 79),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6604 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3719,Z7182,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,Z7240,(R u65 Z22 65)⟩,⟨(R u88 Z1183 88),(R Z5246 u79 79),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1976,Z5738,Z1976,Z1976⟩,⟨(R u120 Z2775 120),Z6660,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4231 u79 79),Z7367,(R u1 Z195 1)⟩,⟨Z1413,(R Z5357 u84 84),Z1413,Z1413⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨Z2998,(R (R Z6838 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z524,Z4451,Z7594,Z524⟩,⟨(R u29 Z1567 29),(R Z5461 u60 60),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6172,Z2382,Z2382⟩,⟨Z3263,Z6982,Z3263,Z3263⟩⟩,⟨⟨Z941,(R Z4662 u60 60),(R (R (R Z7753 u64 64) u108 108) u128 128),Z941⟩,⟨Z1823,Z5576,Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z6436,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3533,(R Z7100 u108 108),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R Z7264 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),(R Z5270 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2035 39),(R Z5771 u60 60),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2818 120),Z6715,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4274 u84 84),Z7491,(R u14 Z267 14)⟩,⟨(R Z1461 u84 84),(R (R Z5379 u60 60) u84 84),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R Z2240 u108 108),Z6030,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3035,(R Z6863 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4518,Z7610,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5489,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2446,Z6224,Z2446,Z2446⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨Z993,Z4704,Z7783,Z993⟩,⟨Z1840,Z5620,Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,Z7133,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7311,(R u65 Z71 65)⟩,⟨Z1355,(R Z5297 u79 79),Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z5809,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,Z6740,Z2893,Z2893⟩⟩,⟨⟨(R u39 Z320 39),Z4322,Z7525,(R u39 Z320 39)⟩,⟨(R u93 Z1493 93),(R (R Z5415 u60 60) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6080,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3087,Z6893,Z3087,Z3087⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4553,(R Z7698 u108 108),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1733,Z5516,Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z6276,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,Z7039,Z3427,Z3427⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5206 u79 79) u84 84),(R (R Z7816 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5666,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2652 u60 60),(R (R Z6566 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3672,(R Z7156 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4200 u79 79),Z7344,(R u65 Z118 65)⟩,⟨Z1392,(R (R Z5324 u60 60) u84 84),Z1392,Z1392⟩,⟨Z2171,Z5868,Z2171,Z2171⟩,⟨Z2978,Z6793,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z4378,Z7555,(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6128,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3181 u64 64),Z6924,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4600,(R (R Z7726 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨Z2522,Z6394,Z2522,Z2522⟩,⟨Z3489,Z7065,Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1135 88),(R Z5224 u79 79),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1950,Z5710,Z1950,Z1950⟩,⟨(R u113 Z2726 113),Z6616,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3730,Z7204,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,Z7244,(R u65 Z26 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5253 u79 79),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 Z1987 39),Z5745,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2779,Z6668,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4242 u60 60) u79 79),Z7375,(R u65 Z221 65)⟩,⟨Z1424,(R Z5362 u84 84),Z1424,Z1424⟩,⟨Z2215,(R Z6004 u108 108),Z2215,Z2215⟩,⟨Z3016,Z6842,Z3016,Z3016⟩⟩,⟨⟨Z531,Z4466,(R Z7598 u108 108),Z531⟩,⟨(R u93 Z1583 93),Z5467,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z6190,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z6987,Z3320,Z3320⟩⟩,⟨⟨Z960,Z4670,(R (R Z7767 u64 64) u128 128),Z960⟩,⟨Z1827,Z5586,Z1827,Z1827⟩,⟨Z2574,(R (R Z6448 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3542,Z7105,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7272 u108 108),(R u1 Z43 1)⟩,⟨Z1317,(R Z5275 u79 79),Z1317,Z1317⟩,⟨(R u8 Z2043 8),Z5778,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2831,Z6721,Z2831,Z2831⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4286 u84 84),Z7495,(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1474 29),(R Z5385 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2247,Z6046,Z2247,Z2247⟩,⟨Z3042,Z6872,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4530,(R (R (R Z7617 u64 64) u108 108) u128 128),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5494,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6238,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3357,Z7010,Z3357,Z3357⟩⟩,⟨⟨Z1003,(R Z4724 u60 60),Z7794,Z1003⟩,⟨Z1850,Z5638,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,Z7139,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3907 u79 79),Z7318,(R u1 Z90 1)⟩,⟨Z1359,(R Z5302 u79 79),Z1359,Z1359⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6754,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4342,Z7533,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1497 93),Z5422,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6094,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6901,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4564,(R (R Z7704 u64 64) u128 128),(R (R Z746 u13 13) u16 16)⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6286,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R Z7046 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1105,(R Z5210 u79 79),(R Z7821 u108 108),Z1105⟩,⟨(R u109 Z1906 109),Z5675,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2660 120),Z6578,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3682,(R (R Z7171 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4207 u79 79),Z7351,(R u65 Z128 65)⟩,⟨Z1396,(R Z5340 u84 84),Z1396,Z1396⟩,⟨(R Z2183 u108 108),Z5960,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2985,Z6800,Z2985,Z2985⟩⟩,⟨⟨Z459,Z4403,Z7580,Z459⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6135,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),Z6946,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z894,(R Z4611 u60 60),(R Z7734 u108 108),Z894⟩,⟨Z1799,Z5550,Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6408,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,Z7084,Z3498,Z3498⟩⟩,⟨⟨Z1148,(R Z5229 u79 79),Z1148,Z1148⟩,⟨Z1961,Z5715,Z1961,Z1961⟩,⟨Z2752,(R (R Z6628 u64 64) u128 128),Z2752,Z2752⟩,⟨Z3738,Z7209,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30336 ok30336)
