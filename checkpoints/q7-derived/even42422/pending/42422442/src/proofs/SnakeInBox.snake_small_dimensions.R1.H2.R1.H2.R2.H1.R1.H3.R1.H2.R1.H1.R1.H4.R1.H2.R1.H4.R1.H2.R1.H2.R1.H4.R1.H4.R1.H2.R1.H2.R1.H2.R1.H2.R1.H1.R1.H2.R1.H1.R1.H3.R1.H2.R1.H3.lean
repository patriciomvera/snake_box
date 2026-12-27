import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 10478164998020038606868) (lf 6641611572038928285712) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 10403037198) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 17181573200) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9739988966106397196292) (lf 878307490117713936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908873) (lf 7896017195049270280216) (lf 1908873) (lf 1908873)) (node (lf 57729259986953) (lf 7969876220142187741192) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9002947947960004640806) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938927759) (lf 918841536971112478) (lf 96217938927759) (lf 96217938927759)) (node (lf 3557187603) (lf 7084324430306089467934) (lf 3557187603) (lf 3557187603)) (node (lf 121510062301325) (lf 129751902421006) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 8707908146763358076998) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 8781388851895389683734) (lf 135804250415303) (lf 135804250415303)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 87421510402190) (lf 7527172381168909221904) (lf 87421510402190) (lf 87421510402190)) (node (lf 175926223011896) (lf 16509747227) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 17181818990) (lf 1925349) (lf 1925349))) (node (node (lf 13490069641) (lf 774708756306296856) (lf 13490069641) (lf 13490069641)) (node (lf 59926403964941) (lf 6641539521041959993372) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 1153035862943596552) (lf 128106595147973) (lf 128106595147973)) (node (lf 893029) (lf 1153035866164822072) (lf 893029) (lf 893029))) (node (node (lf 1224988445433233416) (lf 11543085091) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 1153040261392826382) (lf 13624729743) (lf 13624729743)) (node (lf 7852466233) (lf 9076843038133824847960) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171532435) (lf 13690830915) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288703129) (lf 7379517383576880857140) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401625) (lf 108862657576996) (lf 5973401625) (lf 5973401625)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 8264843990133075312664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940559313576148996) (lf 8707493781512778776584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 8707691955289546227748) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888517) (lf 878296495806578716) (lf 24740957888517) (lf 24740957888517)) (node (lf 15906218125) (lf 6641611578635998052380) (lf 15906218125) (lf 15906218125)) (node (lf 7969930299079227113608) (lf 101164465455116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648378493627318318) (lf 7969885260326791331908) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 12013707411) (lf 11677319203) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 6715398563727063498796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223377) (lf 7674674278363839266836) (lf 6510223377) (lf 6510223377)) (lf 17181884606)) (node (node (lf 48932092846103) (lf 6420151563962208682000) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 7527136373262611120182) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 17181229094) (lf 761883) (lf 761883)) (lf 3375405))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 94568200896536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504384708614) (lf 118756383326216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 8781623046772594769956) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 1008895937198424092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971407) (lf 8264961085922410414108) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 8707691942095406694412) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 9003056050843736145988) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 963869287243235380) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 109962706092076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 91269531746326) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 119309428007061) (lf 85771570872336) (lf 119309428007061) (lf 119309428007061)) (node (lf 499757) (lf 123158187999296) (lf 499757) (lf 499757)) (node (lf 6241755165) (lf 130855037943876) (lf 6241755165) (lf 6241755165)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 6715425569931664982032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 12348489755) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 134154915053656) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740205143287027277830) (lf 918841536031588368) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154485291) (lf 7527136356769936703512) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1153029265873731592) (lf 57730333745221) (lf 57730333745221)) (node (lf 860261) (lf 7305793459875714990136) (lf 860261) (lf 860261))) (node (node (lf 10671480971) (lf 963857187447791646) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 7895981169550786134046) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 6125057700878335901710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781975) (lf 8560262142076933308496) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 1008911876090232867) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953542169) (lf 105564793733166) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 7674674279463350894614) (lf 118211661586583) (lf 118211661586583)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 112159850332176) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 1044925283906158628) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 6789149506826970382372) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 810737553325326360) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 86871887822876) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 1153040260990173192) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 9076770962947600744504) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724190736521) (lf 963864889196724268) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 8264961087021922041886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114362766901390) (lf 90169885884436) (lf 114362766901390) (lf 114362766901390)) (node (lf 1693418338057388088) (lf 1153055659521900632) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 6715326495144419672198) (lf 1008918477656555596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 7527136372163099492404) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 130852890460196) (lf 123709622509769) (lf 123709622509769)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 6715326495137909162008) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 81372987424776) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 1153022670682914852) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 819744752848519196) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 95667980976156) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 127552744914956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976937) (lf 1153030369411907652) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161436819) (lf 963865983540641827) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 7674728321559367811092) (lf 14027432081) (lf 14027432081)) (lf 17248813248)) (node (node (lf 48932092846089) (lf 7379382255796850196496) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 118759604551736) (lf 1810643) (lf 1810643)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 6715398552731947221016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 134149546344456) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 8781695104366632828964) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980976582788) (lf 783715955963707422) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12953444525) (lf 7896071240443822080028) (lf 12953444525) (lf 12953444525)) (node (lf 100344827885064449117683724) (lf 1153051256375050252) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577880243) (lf 1153055658179723332) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 900819985864613942) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 7896125292435443646508) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 118757322850326) (lf 48934106488855) (lf 48934106488855)) (lf 3211529)) (node (node (lf 972878684850667668) (lf 6641539514444890226704) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 117661166649416) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 114362497499206) (lf 14832738461) (lf 14832738461)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 8264952072126085890064) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 13288128539) (lf 1564847) (lf 1564847)) (node (lf 140752589652184) (lf 134155988795496) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110511187370119) (lf 13087408144) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 8707754990291166740488) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108541542600) (lf 1153029269094957112) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222791) (lf 810742501865848876) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 7379481342685233922078) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 8560027918612425900046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913385) (lf 1153040265822011472) (lf 7986913385) (lf 7986913385))) (node (node (lf 118207768879251) (lf 918844288233209928) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710617616408) (lf 8265042160611307880494) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 972895731106496662) (lf 8707800033984021921814) (lf 972895731106496662) (lf 972895731106496662)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 6346382606463792283672) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 936856485035114564) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 918841536568459288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218155) (lf 6641602571436743295004) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013061) (lf 9003074032256896827400) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233612) (lf 1153049060304551992) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9731940489) (lf 810743601377476654) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 109961766567966) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 127553281785876) (lf 1712209) (lf 1712209)) (node (lf 208914994659388) (lf 1153055660595642472) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7896026205551489900678) (lf 14362001475) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 7896107282434980642868) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 101166210285606) (lf 123159866687688) (lf 123159866687688)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 7895918115857467949080) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 7305586267904576503816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1153029267752779812) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720901) (lf 878307490923020316) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 7527082315773431414812) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772262603) (lf 6125057699778824273932) (lf 15772262603) (lf 15772262603)) (node (lf 202317522370664) (lf 9002947964452679057476) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29139004465171) (lf 1008913530592428078) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 8264952087519248678956) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 7969930269934786052116) (lf 123709085556937) (lf 123709085556937)) (lf 3219847)) (node (node (lf 84122774184073) (lf 5829873768000938803216) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 123157516910646) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 134152767569976) (lf 1728667) (lf 1728667)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 878285499884830736) (lf 11208351879) (lf 11208351879)) (node (lf 1368201) (lf 95667712540696) (lf 1368201) (lf 1368201)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 9003074047650059616292) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 878301993499017246) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953444497) (lf 112160655638556) (lf 12953444497) (lf 12953444497)) (node (lf 114912724082885) (lf 90169483231246) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852679221) (lf 8707800060372300988486) (lf 7852679221) (lf 7852679221))) (node (node (lf 810733704834072708) (lf 1008906383028650038) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8265105209906579554348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 134150485868566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 237595) (lf 8264852992934283558928) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 123158993305676) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6376054815) (lf 134153707094086) (lf 6376054815) (lf 6376054815)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 14496784472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 135255768875116) (lf 827459) (lf 827459))) (node (node (lf 110511187370117) (lf 1008913528579162128) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 117657945423896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 8560226073697495678984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 1153030368606601272) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 918828887084204067) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 8264925058224903012382) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027415695) (lf 9002893891570336563214) (lf 14027415695) (lf 14027415695)) (node (lf 7986815033) (lf 9003074071839315427408) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834823) (lf 963880277192015939) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 117659421818926) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 1153049058022850582) (lf 1777753) (lf 1777753)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1044943975603830854) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 7231952429390097743908) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 963877532842246168) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611185293) (lf 7527046286976412385308) (lf 11611185293) (lf 11611185293)) (node (lf 128106595131529) (lf 8559955859918876213260) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307430383788) (lf 9076897063737167347768) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 936828446616682632) (lf 900827139535339566) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 117658348077086) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448785) (lf 17181081620) (lf 5436448785) (lf 5436448785)) (lf 17249001663)) (node (node (lf 31337759301653) (lf 15033983072) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 117659824472116) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123159866572952) (lf 118758396592166) (lf 123159866572952) (lf 123159866572952)) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 6715389545532692463640) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504451858498) (lf 101164197019656) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547845) (lf 9002902910864219226148) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 10940022812) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 7084369465202851627036) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 8560027917512914272268) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 8707836088069808390212) (lf 1990771) (lf 1990771))) (node (node (lf 10182728842672787832836) (lf 12080021539) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 8560262109091584475156) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3318163)) (node (node (lf 119307280507017) (lf 6715317483540607893520) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 112163071557696) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 114362363281476) (lf 6510321741) (lf 6510321741)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 878288798419763216) (lf 13356032135) (lf 13356032135)) (node (lf 1351817) (lf 7084360455804573614104) (lf 1351817) (lf 1351817)) (node (lf 57729796874311) (lf 8707691939896383438856) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1153029267886997542) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956875) (lf 900827138461597726) (lf 9731956875) (lf 9731956875)) (node (lf 1581201) (lf 8265105201110486532124) (lf 1581201) (lf 1581201)) (node (lf 130305886871693) (lf 108861181181966) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443654372) (lf 8560262136579375169606) (lf 16443654372) (lf 16443654372))) (node (node (lf 47830836387863) (lf 918839882200645667) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 6789140491931134230550) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3408145)) (node (node (lf 1269907) (lf 7084324422609508073488) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 140747891343368) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 127557308317776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260741))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 10478164998020038606860) (lf 6715398548333900709904) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 1098963531162615828) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 127557845188696) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 79791760533807327459983364) (lf 900799095143686160) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880969) (lf 8264952076524132401176) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852101) (lf 8560172030501967134728) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1153035864956862502) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 10940039198) (lf 10671497359) (lf 10671497359)) (node (lf 3691405331) (lf 7379472335485979164702) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629957) (lf 134149948997646) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986667575) (lf 1153049061244076102) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558553) (lf 7896026214343152943150) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 9076536757075279380502) (lf 119311441649815) (lf 119311441649815)) (lf 3227925))) (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 104464276209814) (lf 109960827043856) (lf 104464276209814) (lf 104464276209814)) (node (lf 17248559295) (lf 16510050422) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 135256305746036) (lf 1990885) (lf 1990885))) (node (node (lf 13490135177) (lf 783715955561054232) (lf 13490135177) (lf 13490135177)) (node (lf 59927477723173) (lf 6715326497336932417564) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 8560262102494514708488) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 8560262128882793775160) (lf 7315693645) (lf 7315693645))) (node (node (lf 1225023080250851340) (lf 11544059948) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040681615) (lf 9003074035555431710734) (lf 16040681615) (lf 16040681615)) (node (lf 7047159865) (lf 1153049062452035672) (lf 7047159865) (lf 7047159865))) (node (node (lf 100615985488007) (lf 13691805772) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 100067638165556) (lf 12416622745) (lf 12416622745)) (node (lf 6510288969) (lf 114360215797796) (lf 6510288969) (lf 6510288969)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 6346391613663047041048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512599404548) (lf 78074452492296) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 8781478931584518651940) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 783715955829489692) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 6715398554930970476572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 107761535320076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1958123) (lf 8560181070686570725444) (lf 1958123) (lf 1958123))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 7527055302971760164908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632368042000) (lf 8560117993903508357140) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17181819070)) (node (node (lf 31337759285257) (lf 6641512492847125954576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 105565330604086) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 107764488110136) (lf 778315) (lf 778315)) (lf 3391789))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 12282355879) (lf 7895981166252251250712) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 127552476479496) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 9076770951952484466724) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046280383705464964) (lf 1008892084880957468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 7379562406379015110684) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 7969930265536739541004) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 1153049061109858372) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 1008913530995081268) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 7896107278036934131756) (lf 101717107957911) (lf 101717107957911)) (node (lf 1089988771729391762) (lf 101165136543766) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3514795)) (node (node (lf 119309428007049) (lf 8264843985735028801552) (lf 119309428007049) (lf 119309428007049)) (node (lf 499741) (lf 8265105220901695832128) (lf 499741) (lf 499741)) (node (lf 761885) (lf 134153572876356) (lf 761885) (lf 761885)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 7084360451406527102992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 12349300792) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 135254426697816) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9740205143287027277828) (lf 9663963152) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7181033515) (lf 105563317338136) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 7674737322161552801800) (lf 48933166948361) (lf 48933166948361)) (node (lf 860233) (lf 7674728341350577111096) (lf 860233) (lf 860233))) (node (node (lf 11745222795) (lf 963877533244899358) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 6789140487533087719438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781943) (lf 8707836094666878156880) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546404981246148614) (lf 1008911880586788928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543157) (lf 7896071250339426730030) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 7674728322658879438870) (lf 135804116164759) (lf 135804116164759)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 117657408552976) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1098968479434702884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 7231871364596804927524) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 819744752580083736) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 7895918118056491204636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 8707908112678497615880) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315497005) (lf 1153040264211398712) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 963864884029186092) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 7527136360068471586846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855844003982) (lf 101165002326036) (lf 130855844003982) (lf 130855844003982)) (node (lf 1693417238545760312) (lf 1153056759033544792) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7895918115861830975622) (lf 1008918473160097859) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 105565196386356) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 134151425392676) (lf 123709622509721) (lf 123709622509721)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 7084261376612771282968) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 8707529810309797806088) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 7305793448880598712356) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 819740898585133084) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142112669538808283150) (lf 7895990175650529263644) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663051) (lf 129751768203276) (lf 1663051) (lf 1663051)) (node (lf 7449976913) (lf 7969930296323065118788) (lf 7449976913) (lf 7449976913))) (node (node (lf 7748434236364146507923) (lf 963865983540813870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7084360466799689891884) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 8560172037099036901396) (lf 15101206729) (lf 15101206729)) (lf 3162371)) (node (node (lf 10330573011789929414664) (lf 7526956208386795044880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466523) (lf 7896125297933001785398) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 127555697705016) (lf 1810635) (lf 1810635)) (lf 3408175))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 1368229) (lf 7084333434206809341976) (lf 1368229) (lf 1368229)) (node (lf 8486466154191170060422) (lf 135249057988616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 9003056033251550101540) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 878297595452440606) (lf 1171471) (lf 1171471)) (node (lf 11745468561) (lf 8265006121918684200988) (lf 11745468561) (lf 11745468561)) (node (lf 100344827939109294114947084) (lf 82472901722126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16309182643) (lf 1153056757691367492) (lf 16309182643) (lf 16309182643))) (node (node (lf 702645114753925252) (lf 918834390481076278) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505322663) (lf 8265060173910305767468) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 127553416003606) (lf 65426915254295) (lf 65426915254295)) (lf 3293449)) (node (node (lf 7969822186296669536392) (lf 6715326490739862650896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12685058221) (lf 123158724870216) (lf 12685058221) (lf 12685058221)) (node (lf 123160135041180) (lf 118760544075846) (lf 123160135041180) (lf 123160135041180)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 7084369458605781860368) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 13288824902) (lf 1564831) (lf 1564831)) (node (lf 140752589652176) (lf 135255500439656) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13490004103) (lf 963849490866397200) (lf 13490004103) (lf 13490004103)) (node (lf 15772000427) (lf 112160387203096) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9002902895471056437256) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 7674737348549831868472) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745353871) (lf 819749701120606252) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 7527055295275178770462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 1153011674090078222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913369) (lf 9003056057440805912656) (lf 7986913369) (lf 7986913369))) (node (node (lf 87421443301511) (lf 13422362659) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 112161863598126) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270019068054) (lf 9002947939163911618582) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 6420169582758764707864) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 972885282054144068) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 8781397866791225835556) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 10939990040) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 6715389547731715719196) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 1153052355618258952) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233580) (lf 9003074058645175894072) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697043081) (lf 819750800632234030) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 112160789856286) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 129752305074196) (lf 5436448841) (lf 5436448841)) (node (lf 208914457788476) (lf 1153056760107286632) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7896026205551422750854) (lf 14362894422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 112162266251316) (lf 516139) (lf 516139)) (node (lf 123159866687640) (lf 107763280150566) (lf 123159866687640) (lf 123159866687640)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 8264852997332330070040) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 7674521149379438624776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 7969885242734605287460) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 900805692213452828) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594819598) (lf 98966515908636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980235) (lf 6789140486433576091660) (lf 13758980235) (lf 13758980235)) (node (lf 202317522370640) (lf 9076734940747651481668) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 15944596496389) (lf 819754099167117364) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508503) (lf 7084369473998944649260) (lf 65424767508503) (lf 65424767508503)) (node (lf 114912724066449) (lf 8560226080294565445652) (lf 114912724066449) (lf 114912724066449)) (lf 3227907)) (node (node (lf 101715094462613) (lf 6346382602065745772560) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 8265105215404137693238) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 135252279214136) (lf 1663131) (lf 1663131)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 702640711203520528) (lf 13355835527) (lf 13355835527)) (node (lf 1908903) (lf 7895990173451506008088) (lf 1908903) (lf 1908903)) (node (lf 57729259987013) (lf 7674593206973476683784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 7674674288259443916838) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961376916589078724614) (lf 864780749256523806) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1581229) (lf 7896125283639350624284) (lf 1581229) (lf 1581229)) (node (lf 114912724082829) (lf 91268994875406) (lf 114912724082829) (lf 114912724082829)) (node (lf 958565) (lf 9002947965552190685254) (lf 958565) (lf 958565))) (node (node (lf 810733705035423876) (lf 900825483422728227) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651925142) (lf 6715425586424339398702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 135249997512726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3211535)) (node (node (lf 253979) (lf 6420241635954756255760) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 8265105227498765598796) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 135253218738246) (lf 1843297) (lf 1843297)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 8264961079325340647440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 15570526312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 17181802604) (lf 843843) (lf 843843))) (node (node (lf 13490004101) (lf 878287699444989976) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 8707800026287440527368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1071986469458493610) (lf 7969930289725995352120) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44531361898509) (lf 918828892922937388) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 6715425577628246376478) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730823) (lf 9002947934765865107470) (lf 16040730823) (lf 16040730823)) (node (lf 7986683961) (lf 9076897076931306881104) (lf 7986683961) (lf 7986683961))) (node (node (lf 118207768879239) (lf 963880284506996808) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719513) (lf 123156980039726) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288983) (lf 91270471270436) (lf 6510288983) (lf 6510288983)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 7379400274593406222360) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 140751448268880) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 7305739405685070168100) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 711654507528044572) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218149) (lf 94568469331996) (lf 15906218149) (lf 15906218149)) (node (lf 128107668971721) (lf 82472767504396) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 1153055657374416952) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 918829992434565166) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 123155906297886) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223433) (lf 6789140490831622602772) (lf 6510223433) (lf 6510223433)) (lf 17248936127)) (node (node (lf 48929945346069) (lf 5756068777307456864272) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 123157382692916) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 129753513033766) (lf 778333) (lf 778333)) (lf 3309863))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 10846928735012479320070) (lf 7084324427007554584600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664485213765386246) (lf 107761266884616) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547813) (lf 9076689887159191650340) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 10469531676) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 7527091322972686172188) (lf 16040583343) (lf 16040583343)) (node (lf 59928551710789) (lf 8781388846397831544844) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986913395) (lf 9002983993249698086980) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182836929063844724740) (lf 12080930868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93694038668630720082395158) (lf 7527136367765052981292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 9003056024455457079316) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 119309428007063) (lf 7084252365015470014480) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 7896125303430559924288) (lf 4094074909) (lf 4094074909)) (node (lf 794717) (lf 118760409858116) (lf 794717) (lf 794717)) (lf 3277113))) (node (node (node (lf 1122313) (lf 774698305241579536) (lf 1122313) (lf 1122313)) (node (lf 1908901) (lf 7379508360984463310872) (lf 1908901) (lf 1908901)) (node (lf 44535120453641) (lf 1153022668803866632) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7674737338654227218470) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 918821190502735902) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564794618000) (lf 6420241643651337650206) (lf 105564794618000) (lf 105564794618000)) (node (lf 121510062301381) (lf 114358739402766) (lf 121510062301381) (lf 121510062301381)) (node (lf 134706416615604) (lf 8707836089169320017990) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47832447000599) (lf 918839888039215168) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 7896017207143898185774) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 7305649325995941199894) (lf 119311441748167) (lf 119311441748167)) (lf 3440913)) (node (node (lf 1269899) (lf 7527046280379342618640) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 10403020812) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 129756331606096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293509))))) (node (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 103914386137229) (lf 95667175669776) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 140747891458070) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 129756868477016) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9740205138888510980100) (lf 918823943845543952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936279761125512) (lf 7084369463003828371480) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874309) (lf 8707745983091911983112) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1153049059096592422) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 10603749406) (lf 11745239183) (lf 11745239183)) (node (lf 7717969971) (lf 7527046288075924013086) (lf 7717969971) (lf 7717969971)) (node (lf 121509793800333) (lf 135249460641806) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880279) (lf 1153055658313941062) (lf 16577880279) (lf 16577880279))) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 8264961095818015064110) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 1153011674626949142) (lf 135804250415255) (lf 135804250415255)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104464276209806) (lf 7896107262643771342864) (lf 104464276209806) (lf 104464276209806)) (node (lf 12953559225) (lf 2097179) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 17181868148) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 878297595049787416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 7084261378811794538524) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 8707836055084459556872) (lf 119311039013063) (lf 119311039013063)) (node (lf 893005) (lf 8707836081472738623544) (lf 893005) (lf 893005))) (node (node (lf 1225023080250851336) (lf 11543273516) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 7527091324072197799966) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 82473304375316) (lf 16040648847) (lf 16040648847)) (node (lf 1693418338862825528) (lf 9003074076237361938520) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118208171532423) (lf 963882476215304259) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 8264961099116549947444) (lf 12953526425) (lf 12953526425)) (node (lf 6510288921) (lf 118758262374436) (lf 6510288921) (lf 6510288921)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 6420178589958019465240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 9002650693891923230728) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 9002839860469435924516) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 783712101566103580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 7084333436405832597532) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 108861046964236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1958119) (lf 8707755023276515573828) (lf 1958119) (lf 1958119))) (node (node (lf 12013723795) (lf 11677491246) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 95669054717996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 8707691946493453205524) (lf 14027432137) (lf 14027432137)) (lf 16510730430)) (node (node (lf 48929945329673) (lf 6715299469142098378768) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 8265006136212335362102) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 108863999754296) (lf 778267) (lf 778267)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 12282290311) (lf 8264916047727113371672) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 129751499767816) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1153040262869221412) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582794) (lf 774708756708950046) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959233624260750) (lf 7527136358968959959068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 9002947933666353479692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662515) (lf 9003074065242245660740) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339658901) (lf 864791194952532022) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 8265042159511796252716) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 828746454143238280) (lf 6346391609265000529936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 112163608428616) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 135253084520516) (lf 15101305037) (lf 15101305037)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 7527082309176361648144) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564855) (lf 13153894427) (lf 1564855) (lf 1564855)) (node (lf 1153045214430691536) (lf 17181638744) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 7896071238244798824472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7969885227341442498568) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 7969876246530466807864) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 783720904101576748) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 6715398556030482104350) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 7305649321597894688782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577650871) (lf 9002983999846767853648) (lf 16577650871) (lf 16577650871))) (node (node (lf 87421443301523) (lf 1008911876090257472) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 8265006131814288850990) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1153030366324899862) (lf 135804116066455) (lf 135804116066455)) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1098979474550980664) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 7305658340891777351716) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 13624254603) (lf 13624254603)) (node (lf 11611234469) (lf 8264852999531353325596) (lf 11611234469) (lf 11611234469)) (node (lf 119310502125705) (lf 9076842994153359736840) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307900154029) (lf 9003056044246666379320) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956873) (lf 1008900885470511148) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025196665124454420) (lf 105563719991326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130855843971214) (lf 107762072190996) (lf 130855843971214) (lf 130855843971214)) (node (lf 208914994790492) (lf 9003074085033454960744) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7896026205551489900690) (lf 1008918479804039244) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 8265006135112823734324) (lf 499755) (lf 499755)) (node (lf 119311441666201) (lf 135250937036836) (lf 119311441666201) (lf 119311441666201)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 7526983234382605828120) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649893058) (lf 82472499068936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 7969876235535350530084) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093899) (lf 864780749122306076) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594852390) (lf 8264925057125391384604) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12175328511995280900106) (lf 135249326424076) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944145) (lf 8560226106682844512324) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 963877534318641198) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 7527082324569524437036) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 8560181044298291658772) (lf 14027399313) (lf 14027399313)) (lf 3187075)) (node (node (lf 10330573028832560988180) (lf 83572547584016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 855787295240175770) (lf 8265060179407863906358) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 129754720993336) (lf 1810587) (lf 1810587)) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 12416508069) (lf 7379481339386699038744) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 17180983304) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 9076843009546522525732) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 810737553727979550) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581231) (lf 109961632350236) (lf 1581231) (lf 1581231)) (node (lf 100344827939107644646129676) (lf 6051207674188580175886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007157) (lf 7969930297422576746566) (lf 2007157) (lf 2007157))) (node (node (lf 810733705035423890) (lf 12215148598) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135801968320663) (lf 117659287601196) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 129752439291926) (lf 65426781003847) (lf 65426781003847)) (lf 3326217)) (node (node (lf 972878684850667656) (lf 7526983229984559317008) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 8265105225299742343240) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 127556637229126) (lf 6510338135) (lf 6510338135)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 10551816850382935736334) (lf 7379517363785671557136) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 13959913552) (lf 1581121) (lf 1581121)) (node (lf 140752589619408) (lf 17181769832) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 84122371432581) (lf 963877532305375248) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452171) (lf 7896125281440327368728) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 1153030365385375752) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 7969885253729721565240) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 864785697394393132) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 95668115193886) (lf 1482805) (lf 1482805)) (node (lf 14027415751) (lf 7674674275065304383502) (lf 14027415751) (lf 14027415751)) (node (lf 7986913337) (lf 9076843033735778336848) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985504407) (lf 13422362691) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 7896125293534955274286) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270018969750) (lf 1153035863883120662) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 6641530511643681980440) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1044942876092203076) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 9076545771971115532324) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559947) (lf 10201096216) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 7084324429206577840156) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 1153055654153191432) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 1153051259327840312) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026940557) (lf 878301994572759086) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 7896125284738862252062) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 134150351650836) (lf 6510223437) (lf 6510223437)) (node (lf 1711431637323710524) (lf 1153055660864077932) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1253401) (lf 15033720928) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 7896125296833490157620) (lf 516123) (lf 516123)) (node (lf 119311374549144) (lf 108862791794726) (lf 119311374549144) (lf 119311374549144)) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3424633) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 6420241640352802766872) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 8707538817509052563464) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 8560181053094384680996) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479126669) (lf 900827138327379996) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452175) (lf 7896017197248293535772) (lf 11745452175) (lf 11745452175)) (node (lf 1925323) (lf 7305649320498383061004) (lf 1925323) (lf 1925323)) (node (lf 202317522337872) (lf 1153035866970128452) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 29139004497941) (lf 864790095440904244) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 7527091331768779194412) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556881) (lf 9002947938064399990804) (lf 123709085556881) (lf 123709085556881)) (lf 3260675)) (node (node (lf 119307280507029) (lf 6420169578360718196752) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575901) (lf 109964048269376) (lf 4362575901) (lf 4362575901)) (node (lf 120960373571738) (lf 17181376568) (lf 120960373571738) (lf 120960373571738)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 8264925054926368129048) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 1153012773199069192) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1153022670817132582) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448974183116652550) (lf 878307491057238046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1417361) (lf 117658213859356) (lf 1417361) (lf 1417361)) (node (lf 130305886871749) (lf 101164599672846) (lf 130305886871749) (lf 130305886871749)) (node (lf 958517) (lf 9076734941847163109446) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 900825489529700416) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7084360467899201519662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 17181098006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 1286299) (lf 6641602564839673528336) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 123159664394326) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 17181491270) (lf 53332690018385) (lf 53332690018385)) (lf 3178821)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 105562780467216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028284) (lf 15838961772) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 134156391448686) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268844169) (lf 734173610880778264) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 8265105198911463276568) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 9002947931467330224136) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 8707800052675719594040) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 918828887084392492) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 7084360459103108497438) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027382927) (lf 9076734911060837531662) (lf 14027382927) (lf 14027382927)) (node (lf 7852597337) (lf 8707908156658962727000) (lf 7852597337) (lf 7852597337))) (node (node (lf 118209782161559) (lf 1008916280780783688) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 8265105211006091182126) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348761) (lf 101166076067876) (lf 53332287348761) (lf 53332287348761)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 85772107743256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 1044953871208480856) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7969822192339821985828) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 878288799225069596) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992653) (lf 7895981168451274506268) (lf 12684992653) (lf 12684992653)) (node (lf 119311039013001) (lf 8707538819708075819020) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960495) (lf 1153056756886061112) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 918829986596020270) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 8265105202209998159902) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 8560027921910960783380) (lf 53331750363153) (lf 53331750363153)) (lf 16577847487)) (node (node (lf 31337759301641) (lf 5829855753602429288464) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 8265105214304626065460) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 130853024677926) (lf 761939) (lf 761939)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 7379472332187444281368) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 108860778528776) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 8560262117887677497380) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452239) (lf 100066027552796) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 9076536751577721241612) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986896947) (lf 1153040265016705092) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657363) (lf 12080144436) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 105564659515436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718232147) (lf 1153049057888632852) (lf 7718232147) (lf 7718232147)) (lf 3416479)) (node (node (lf 101715094446217) (lf 7379400270195359711248) (lf 101715094446217) (lf 101715094446217)) (node (lf 499765) (lf 8265060184905422045248) (lf 499765) (lf 499765)) (node (lf 6510321693) (lf 127556503011396) (lf 6510321693) (lf 6510321693)) (lf 3359035))) (node (node (node (lf 13745036271623) (lf 810737552788455440) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515657) (lf 7527082313574408159256) (lf 1515657) (lf 1515657)) (node (lf 57730333745223) (lf 7305793433487435923464) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1153030367398641702) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 918823944785068062) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466419) (lf 6641602572536254922782) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 118756785979406) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443654324) (lf 9002983994349209714758) (lf 16443654324) (lf 16443654324))) (node (node (lf 30238650327059) (lf 918839882200670272) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 8264952088618760306734) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 7969732112650693017622) (lf 135804250415315) (lf 135804250415315)) (lf 3457297)) (node (node (lf 1286173) (lf 94567664025616) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 882790748511567884) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 134154378182736) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342661))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 8264925050528321617936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 11007123492) (lf 1581247) (lf 1581247)) (node (lf 141302345474265) (lf 130856380121176) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9740205143286557491204) (lf 918813493921603600) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9002893888271801679880) (lf 44535120437257) (lf 44535120437257)) (node (lf 860263) (lf 9003074048749571244070) (lf 860263) (lf 860263))) (node (node (lf 96217938911371) (lf 13087522846) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 94568603549726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 17181032462) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880247) (lf 1153056757825585222) (lf 16577880247) (lf 16577880247))) (node (node (lf 84022336846697872777953286) (lf 963875879145463872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 7527136368864564609070) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 7305658333195195957270) (lf 135804116164807) (lf 135804116164807)) (lf 3293461))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 8265042144118633463824) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559293) (lf 2097307) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 17181884534) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 810731499300347928) (lf 1006739467) (lf 1006739467)) (node (lf 11068316684945203691532) (lf 7526983236581629083676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 9002983960264349253640) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 9002983986652628320312) (lf 892973) (lf 892973))) (node (node (lf 1225023080250834952) (lf 963864884028997667) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 100066161770526) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855844004038) (lf 8559964871516177481748) (lf 130855844004038) (lf 130855844004038)) (node (lf 1693418338862694456) (lf 9076897081329353392216) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118209782210711) (lf 963882483530252364) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 7379562419573154644020) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 127554355527716) (lf 5973286937) (lf 5973286937)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 6641539518842936737816) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 1152999579059339272) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 9076626836764408348708) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 878297595318222876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 7527055294175667142684) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 114358605185036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1958063) (lf 9002902928456405270596) (lf 1958063) (lf 1958063))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 7895990184446622285868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 7305793440084505690132) (lf 15101206733) (lf 15101206733)) (lf 17248821441)) (node (node (lf 48932092846101) (lf 7084234350616960499728) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564827) (lf 109963377180726) (lf 1564827) (lf 1564827)) (node (lf 12765570287955020955674) (lf 114361557975096) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3522861))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 6641611576436974796824) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 130851011411976) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 8707908128071660404772) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 774706001822973982) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433773) (lf 105563585773596) (lf 1433773) (lf 1433773)) (node (lf 100344237589254090412032012) (lf 9003074034455920082956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880275) (lf 1153052359644790852) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 878307492667850806) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 112161729380396) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 114359276273686) (lf 65426915254343) (lf 65426915254343)) (lf 3178761)) (node (node (lf 972861642219094152) (lf 6420178585559972954128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 7896125307828606435400) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 17181474884) (lf 15101304989) (lf 15101304989)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 98965710602256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 13154607172) (lf 12819226783) (lf 12819226783)) (node (lf 123709823844560) (lf 129757942218856) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 10268778631) (lf 9664225296) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 8265006119719660945432) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 8560181037701221892104) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241481) (lf 8707746009480191049784) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480967) (lf 783720897659125804) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 7084333437505344225310) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 7969732108252646506510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1112522164304265398) (lf 9076770976141740277840) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834835) (lf 1008913531800387648) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 109962840309806) (lf 4362543129) (lf 4362543129)) (node (lf 1108004270019068102) (lf 7969930271034297679894) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 5829873772398985314328) (lf 417827) (lf 417827)) (node (lf 581699) (lf 891820488761327684) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 7969741127546529169444) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 878307490654584856) (lf 11476787339) (lf 11476787339)) (node (lf 11611234445) (lf 6420241642551826022428) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 1153049057083326472) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497500845) (lf 9076843020541638803512) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14026940559) (lf 1008913530458210348) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 118757188632596) (lf 130855441318030) (lf 130855441318030)) (node (lf 208914994790460) (lf 9076897090125446414440) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026202252887867526) (lf 14362632278) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 109963242962996) (lf 499739) (lf 499739)) (node (lf 123709622395033) (lf 17181212708) (lf 123709622395033) (lf 123709622395033)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 86871619387416) (lf 99517413499013) (lf 99517413499013)) (node (lf 918844288368394372) (lf 6124994647185017716744) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 8560172045895129923620) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 864776894858919964) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328842320922066958) (lf 7084360458003596869660) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679563) (lf 17181016076) (lf 1679563) (lf 1679563)) (node (lf 7315726417) (lf 8707800059272789360708) (lf 7315726417) (lf 7315726417))) (node (node (lf 15944596496403) (lf 1008901984982138926) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 1153030366190682132) (lf 15101206673) (lf 15101206673)) (lf 3195139)) (node (node (lf 10330573028832560988168) (lf 8264825971336519286800) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 130854232637496) (lf 1728715) (lf 1728715)) (lf 3277107))) (node (node (node (lf 10134610055) (lf 734170311808974864) (lf 10134610055) (lf 10134610055)) (node (lf 1515687) (lf 7527055291976643887128) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 1153011673687425032) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1153049058962374692) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 819744752982736926) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433745) (lf 7896107269240841109532) (lf 1433745) (lf 1433745)) (node (lf 100344827939109294114897932) (lf 1153003977508569102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958579) (lf 8560226107782356140102) (lf 958579) (lf 958579))) (node (node (lf 810731505810817156) (lf 12214362166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 130851950936086) (lf 65426780905495) (lf 65426780905495)) (lf 3178765)) (node (node (lf 972878684850651272) (lf 86871082516496) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12684992669) (lf 117661435084876) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 130855172161606) (lf 6510338079) (lf 6510338079)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 10551960965571011592206) (lf 7527091316375616405520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 14496235547) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 134156257230956) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 1008885487810928656) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 8265060162915189489688) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485877828) (lf 7969930263337716285448) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 9002902921859335503928) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 864785690951942188) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 7895990176750040891422) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730827) (lf 1153022669206519822) (lf 16040730827) (lf 16040730827)) (node (lf 7986815065) (lf 1153049061915164752) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171548823) (lf 13423370312) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 8265060175009817395246) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 1153040261929697302) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3473693))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 6715317487938654404632) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 972886381565771846) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1153012775078117412) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626571) (lf 13087473688) (lf 42332338626571) (lf 42332338626571)) (node (lf 12684992677) (lf 7379472334386467536924) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 1153056753664835592) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307833036972) (lf 1153052358839484472) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 14026940553) (lf 864786796906020910) (lf 14026940553) (lf 14026940553)) (node (lf 103916265447573) (lf 8265060166213724373022) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395921) (lf 135249863294996) (lf 53331750395921) (lf 53331750395921)) (node (lf 17249001711) (lf 1153056760912593012) (lf 17249001711) (lf 17249001711))) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 8265060178308352278580) (lf 417835) (lf 417835)) (node (lf 1008925627905540248) (lf 114360350015526) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 6641602569237720039448) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 91268592222216) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8707755005684329529380) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 918820090991370268) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 8264952078723155656732) (lf 11745419407) (lf 11745419407)) (node (lf 1663115) (lf 7969732107153134878732) (lf 1663115) (lf 1663115)) (node (lf 202317388120144) (lf 8560262135479863541828) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 29139004465157) (lf 918833290969448500) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633258023) (lf 100067101294636) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085524113) (lf 1153035863748902932) (lf 123709085524113) (lf 123709085524113)) (lf 3293443)) (node (node (lf 101715094462601) (lf 6641530507245635469328) (lf 101715094462601) (lf 101715094462601)) (node (lf 532541) (lf 8265042170506912530496) (lf 532541) (lf 532541)) (node (lf 1810525) (lf 108864805060676) (lf 1810525) (lf 1810525)) (lf 3408183))) (node (node (node (lf 13355901063) (lf 734173610343907344) (lf 13355901063) (lf 13355901063)) (node (lf 1515685) (lf 6715425574329711493144) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 7674674271766769500168) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 7674728331454972461094) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 900806791725080606) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953428113) (lf 123155772080156) (lf 12953428113) (lf 12953428113)) (node (lf 112713566560397) (lf 107761669537806) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564533) (lf 1153035867104346182) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650343447) (lf 900827140743299136) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 7527082325669036064814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 6125057705276382412822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3375377)) (node (node (lf 1302683) (lf 6715389541134645952528) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 10402988040) (lf 4362592303) (lf 4362592303)) (node (lf 53332555800657) (lf 118761215164496) (lf 53332555800657) (lf 53332555800657)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 8265006115321614434320) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223028280) (lf 16375513115) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 135255903092846) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 878288798956634136) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 6346391615862070296604) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 9076734907762302648328) (lf 119310502125765) (lf 119310502125765)) (node (lf 893035) (lf 9002947957855609290808) (lf 893035) (lf 893035))) (node (node (lf 44531361882121) (lf 918841537910636588) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 7527082316872943042590) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040730767) (lf 9002983963562884136974) (lf 16040730767) (lf 16040730767)) (node (lf 7852597305) (lf 9003056061838852423768) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985488019) (lf 13691543628) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 7084369478396991160372) (lf 12953526453) (lf 12953526453)) (node (lf 5973401673) (lf 107763145932836) (lf 5973401673) (lf 5973401673)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 7895909108658213191704) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681079912863791333380) (lf 140753058881640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 8560118002699601379364) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 774708756574732316) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906349229) (lf 8264916049926136627228) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769540) (lf 90169349013516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927727) (lf 7674737355146901635140) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 918841538044854318) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 6641611587432091074604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 8560036929110215540756) (lf 5436416017) (lf 5436416017)) (lf 17181884654)) (node (node (lf 48929945346057) (lf 6346364587667236257808) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 7379562420672666271798) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 135251071254566) (lf 761931) (lf 761931)) (lf 3309867))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 7527046284777389129752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 114358336749576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 8707836070477622345764) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6346382602072256233604) (lf 963856087936163868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 7896026204447548293148) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1153011673955860492) (lf 44535388872717) (lf 44535388872717)) (node (lf 7718199347) (lf 8707908145663846449220) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 7896071249239915102252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 90170020102166) (lf 16309215443) (lf 16309215443)) (lf 3449251)) (node (node (lf 119307280490633) (lf 7526974222785304559632) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 117660629778496) (lf 4094009373) (lf 4094009373)) (node (lf 761933) (lf 129755526299716) (lf 761933) (lf 761933)) (lf 3391803))) (node (node (node (lf 40133852274697) (lf 819744752043212816) (lf 40133852274697) (lf 40133852274697)) (node (lf 1908921) (lf 98966247473176) (lf 1908921) (lf 1908921)) (node (lf 48933166964745) (lf 7674728314962298044424) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 8707800042780114944038) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 918821190502998046) (lf 9731956871) (lf 9731956871)) (node (lf 3691421747) (lf 6715389548831227346974) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 127552879132686) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443539636) (lf 1153040265150922822) (lf 16443539636) (lf 16443539636))) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 7527091332868290822190) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 8560027923010472411158) (lf 119311441748119) (lf 119311441748119)) (lf 3522833)) (node (node (lf 10478020865789331144716) (lf 8264916043329066860560) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228243487) (lf 936833944040112140) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 135253889826896) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p30479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1752844c6b3210f18c437c5085885a191c2205021886e128c81050838b72118c2d950818cb2408a7b2c4351ec941be1ac906ea0ff19ac2b7845ea0fb021c3b5c82b0ed50dde33f806d08d50dd61ba83c306ed41ee01e8129209140061149000a0df08ac83750798f6e1dd64288774a0ef18dc31590758b0611aa839c00d001206a2838c009035541be332806104c11ee6115813d03720d3c130818b0f721e2e422878a8693153c307434586920ef41a2506d88c6163a7dfc4111f7d41ae25986510d2141a61eb83e11695419e2068740836306c469581c51b9106c60e181c91a5d06b60d88015035941961fc85ef1fe51bfe26785288dfb1bfc31186fc8d73006c0668f708d6f1ae431086b6a0c7184425e8612a0c315442f28512a0bf177c05f8ff70d564176155905b90ce1f1642787c48f8f1fcc3e3505985120b4282bc0a901bd08961e083bb04494156084802484d3102c2078268a0a710241b75051827e06aa827c6571f4d09061148033054a0902826c13f02dd412e0548114a09302a407150158772405442f4f8583ee3e142ea5047846641163408268a08717943075041886a179422a47e387721fcc3f147d990ae1f6281fc4350cb211527e0c40f1f81083e0fa820ea07b02a4070503b846a0a44012502980b240a281cc35104c11ffe3b3874d8e9a1ffc22e4f27802e18ea75cc66f08bb10bc22e444d886a1132754ceb90e3e1c747544eb99d721c8c7935037885e019422f5035886a010c22a503386120f32751c7150e263a8a818c04d02d540be0a3857f0ac540b637a8a0e8f531ea4815c85d0ed1206e805881aa05310bc22e8085204f1ffc42d8766a04b1b1c08a8528a04710d425b90218086114a80fc63b0dce175280ec5f30e91406e11480330c82091280cc4b50d211b9637286f8a02f001c3d3885b0e95405643687dc90c30fdc20c475d90c21d7441785fca0270f5420d501190ca2156393875f8ebe2152807c3d70e5d40362ed872c887f10b421f4459885e1162805c85b0ffd40261148240a00f01a40525005885a18fc242843e8f571dc43d55003899e142a800c3210c8200dc1214fff827e05aa113c197044d03a6209874281cb039400580e89ffb14dc0914f6788163d9a7f9cff30bf93fee38687409ff307cc1fe817704313f8e1fb8fe29fef0f8435587329feb17fc7f9c41d0b7f20d441b87ee89df07dc11144e989d216fc2774ff18bbe1a947ab4fef8e8e3fb620387429fd715d441087a082e7195431d416d82da00340b94751809a113a3a7c0070ea21d3a279c0ad09e6038a3c7c8570f1d3fa620887449b6b194422647b180aa015c02c805300a21ec467c8d651b6a0b5c1398ded1fd21a046f9871904de37127f4c2731bda08cc13782691b8a0db438c8df29fbb190412047b1823e015402987b11ace147467547b1823e015c02980510f6233ec6db82d704e63ef41378df906da371c38c8dfe8f63015c02980511fba1a0c3c3826f0a3a09cc67f8cfd0e4633d23c3c4370f611d663ac87869fcf160423542df815e0b7c08a4fe586120dc27f1c3d708393f86026816e9fbf04fc0d747db908a1f6a7eec51d19e53f6e27d85d49fb3195c28184549faf14542c485d49fab197402784508ff720ac3fd4fb190ba1ea23d8c583094a11aa3adc75b0f6102c60fd80b08f3b3ec43ce4fd38bca133c2a3850a8ecb1e942ff876510713f4600d81b29f8f3f1c3ce4fcf84d219f434087449f9b08cc1344fcb828a06a27e4c5510c1d3d262f38f489f8f21b44164fc58a3e14946f44fc39f6a17fa7e0c1f7022608927d7c1f51f5d3efe36387429f7b08cc34182688ee321443b84fad83ea3eb23fcc15b0ff21e1642287849f771b8437c4fb990ba1fda40ec86d10393ede3c9882e8f87218c3e14fb59ea620ba7d9c81d1f6321b442f48218ebe20827d7c5e91f5b0fa41074fab8ff620ac3d74f4b8bd23d2a7d4c6f507ba1cc27d3c6950d653e9633986909f47193c37d862b0d213e867d0871d0e3e37227d0cdcb0e42380a7cfcdd11c121c8c7084f9d8ec621a2426c8610d4e1d7442586d68ec31d844264f7d87be3df27c6c3db1f193e6e1d5835c9f330f241724f9781b2083a7cac235046e0f327c9c0eb05c93e460ce81e69f1f1c4c3888e029f1b178c37a87309f170fd47b64f898fd21e4e43187929f0f3dd420c4f85828e088a3e8c8630fa13e0e21c843b0ba93e0606d824f05853d567aa86d69eff1a9c1554f7d8bc61a9c3994f7b86120a3c1f583cc9ef307c42f182009eef0e2c37a84190e5e3dd67a987e89ee70fb40b2820c9ee3083c10583ed02dd3dbe16883b706b93db617f835c9ed70e740f64f698bc61cc27b3c1f7032a088a7b2c65908a53d8e3d387b390b61eca3f8c7650fe120ee3a6883b0c393d861ce808f033207b23e6c84f0f993d7e16888490f9321b43e44f5d827e00927adc1f704493d6612582849eaf1b4c3998f5590963d4e43188609ea307cc1fc841d04363d3e3f38f4d90da1e727a5c1f501ba3d261f7820e9e8f0fdc3ccc3d503e2107405d87ef04061d8e3b187989e8b07c405d82031e87048c7a0c79310c61de2210c6310c5207dc1118197032a1c3a106c1f50419107e21083a9083d3cfe0f885dd07aa080279ec1f30bde0fe410c4603814607ba300c6030b76180279dc38307ea107a79cc4d50a4d) (ReplayFast.packedGroup 6 0x28526c1cd7f1af21c646c14d5f9abe07748734d5f9abe369402d8da71a52367c65f8d9b0fe604f4018842d014e08ac8854e4d9f9e01b47a28e4f1c9a121472e4a25944a445e6d091159b4a15a46af5111a2024442889cd9b1b3a444c1a78d5ea227425c6d051118086438c229844f221f195c86f5101808643e603691009cdb39b487c510d80da3d12884c65108a5134e26980b09eff0d3c1a88d8290c7137c21f4095a212218c7bf803d012a368a431c06910c63d147bf8043001a368c7e781d91f2d442e3a587f490c7218c884c0691efe00347cb48639b463dfc0068043007a218c04ac095144643d6678811b197d439e87390fa90c701a472790f5217e3dc47cb81d703b2218c71e50f5a1ea39542428e4a9c9f123c2418e4ea20f3ee486851059e9a0862881c67b08d54406235861f08a53dfe7bf827d1b3943fe6d38da50e2e36b287ecda7091e369287dce3d21f3391c38b8e3ea1ef137c80250f588f211bc7274f7f85023dfa80cd0191d713dfe7bf806921ce076405290f500d209c40988cf11f2e36846cd8cbf00be04ec09f842f04563ae40538d29100200c43a750f5a17e43be6d387191b5939b638d87231cd9439e6d287231b4d3dfe7bf81d90b6942e62e785289eff3dfc6d1509f9b4a11dc6d04f7f850209c47bf90bf10c6123c6d3507f819200927c5c13f1f16414283cc5e707da083a82fc5e7041503d607a907904bd3dfe7bf8e5308f2397280cc8070f7a097a7eed0e90c1d3f3e7e78e5308de39327e7c48308ee392a7d0c4131eb53e7e3c2800690c7343c72e8e2f1cc60174431808a9f2f06ac7c5c1af08163d6a431c66500ba1eec40288631ca611e422e4f7f891e11dc72a4f718d0611aa7a2c67508d53a8e077874e90db438c3074863a17e1c64731485b80ca427a423c05d108d215e0fa8f7090a30f7c7a2436b8cce0daa427c3e120bd21161198fce90830f847bf483f9f423e7a41bc43521dd20d6032907e9057019485c48298e223a8a413c2291fb920963289018840307c4100421583e6085210dc1f30435205e2f48f96847f08a411f42458452091211ec2290479090e1148242840707c410141ff83e207fa221c42d088520561be8f8a843b07cc10e421983e6086210bc1f3042d096e115825a88bf10bc22f425f8456097a12ec22b04b9118621784608fe7122487347a58fe61e923cdc7f30f351dfe3f9877e8f9f20dc3e74813906e20d23f2c837102d1db63f2876c8eaf20ac3ab480590562012407c84f10292036427880c8efb213c3be480b90ae202a3e9c8570fa51efe43187be8eab218c3aa47e190c6204a2e3c86d0b8d1f5643687d4860f211418344cd90a213323a5c85b0e951876420861c8fbf20fc30e45c7904a171a3e7c8290b8d1efe41385c6899b203c26643b98fc20ee23aac7df07710c1e3e78306851b1efc14640078eaa001a3a9c753000d1d2e3a580068eaf1d5c00350898caa4222879c6310d6543c62f3860ea0ef01dc83b50a380ca428a1bbc43706ed09a6119826884831914120502f887640ba75cc0651d71089e0fb82268ea310d43a84fd9886a3f626dac4351b691e1e03b878685bf01c416f4f4983ea3d220a5c1f902950a6611a8298841307d4104420b83ea082a108c1f50421094e1188252889f10d42274455886a1152235c43708d50c4e11b83128ac710ec2b1422183ee088210fc1f7043d3da61f18f6888a310d422850bf8cfe42fa7fdc40d1ff53ef603c8fbc9fab10d47ea50ef89fe1142876c18d004943ae07b8024a1d3172c295444189121102873c0390881439600d80dea1c7172c29450ad8cae42b27bdc4091ef5438618a816e8f7b1f943de50df899e143a86ec4270799436e2e78596a1b3133c29346b98bd21ae2220c42d0c7e110286bcf89082d431e21790c6a1ab050c2ea50d384560b2412f50d1885a1102130c22b04c142ce11586652165426e16c904486d708ac1b582c921351ffe33187fea19f0464042504580ea08cc1b69044a19b19547dd50cb8cc61172864c02b038a021a085c10b0049431e2b4845ea18b1b1c7f450c38fee021a860c5e5217941d603b9074a17f10dc03b858d08d51ee603087b8908f08ac33482c90d26098442386c0a17b133c2ea484390a2210a423c7bd0fca211a850c65121411f7643687dd077142ae33a90aaa1770fac1a3445b885e116a85cc34f214542de0ef803f0149425e0329097214542d6032808b212f425c3de4453886a114a3c4c85b0f1142ce1a78260a15b10d402490aca133016484c8086a163133c295408b8456022a111c223209541d633a8437095641d2857c62d0c5e009283fc42f06b241fc851908fa11e2012856c50708a113de28284f70ba942ae32890aa9fcf161c2ea485d886e19cc2558fe686d7199c22e436786ce0dac1e6483d90ba20f430e50398456015c045c66d2071022634a86b480030224000808aa157128434850a9885a00bc2204fdf83a63f7a850c4352141421e84386b0a14f1e4c3cf502b852e0f323fbd02b0fed42961028170a143013485050a3845619bc13050a1896a114a84fc42f045619bc130845f213b0d2c2b2870ea1372014847825ea1331db484bc7e5100e3ae284ac42f0cd6159c22f5093882613ba15ec2bd055e0f32848cfb91001423e41587ba8e9b1d343fa508d8582141c071508b8afe)) (q (ReplayFast.packedGroup 6 0x2892734c17b06b9399e17f87dc9ccb3994273410182023d6a732c80f0f2d1f963f288689cc721943af872a9cc3219c40784ea9cbf034c1074e5d8bce3eb272dc5e7041d361e200839b085531c605f80ed04363ff4628c77d0f45313e6c38c5100ca018c6274c519b0e31c40308c509b0f015402b80591b0d396602b847f0cde021c813845e895f12bc8864207808a05c40fa82070ba9395e0378f5c9cab19bc12f4e5382820c4a727c69907990b8e03882e29c9b190401687690ece3ec43d988270486336c1ec82891c991ec604387b100013936332805719b6098417f83fb07730b443e683b89c97430c8424441805643243fb84409c8f12d42294e3f808a38fc0b88f9520fd39160de834f0721390e3ee87c10555186e015848b21a1061e3b387890f661da41158d3b069e04f430d825b1d46061a66fc4b119bd390604087a9048533763258cdc9c7f01148524e3d903e15c2282c5051c7701242274e39893e113a32ec65d009e115271bc29907991a6634c82989c6b00bc0434e338286158a718c02900a6433a19cc13f067205ba717c4b108a538b62c1849f1ee138ae32e804f08a538a628a8da78af61752676c04919d936860e48000906f194425988369b3701347b24837809220da6c2c4a108a5360e29085d49aff0c8c6bf4d818c9e1a426bfc6490485218e32588628d37199c014811f20511346268869a9afb0c241b94d7b827e13ba6bcc74b0ede031a6bbc1d9200d00e601c8321048534ee030834f04c134a60c8814a8ffb00ec32590d106421ff43ad82429a231fcc3d34d0f8ce21a42686c043089d342e7d88381048534267d8824299e305941f685e9041933b627f844e99bf13fc2ac4cdd807643841214cdb8cca097a66bc7690ece3ec43d982432012097c13083d906360a241fd87550fae0d72289c0572191143628685cb0a250b8e171867d1f99335609f90eb20a13346012819f0229061e09e81b9030d1a5e03190c6856b0ad434b8834997f17f43df882e98530c2419f4297852e18ea2e9c5d30a512fb631486b0908f1a6441ac0ab053102561388094903710147ad48038bd228923bac4dd2009150e75c881b0a851d3620683cc86d71fac20f43638f263cfa0b9c363035d04ee03090b2812b0a0404a846d04fa04ec0ba836b1a2238c471f834f1b06395421b84ad1cba39b4390867f1cd639bc37087370e1e39a4206884706de14ac733823709aa05ca1b5c13b04fa0254236836b1a12342c1a790970eea34321b5c13b012a368c1b5827d19a10dae02d827d08da1d344018e3b106a0dac7238e430e6e3922401c4ad1c7a39b472487370d9a390a3a6c05b08da42cc3dd88051d721c8c3a684ad185104ee13e8095014611b409d8ced1a12344468587751a1a335c84b47f3a0163ae23bac4ad1a1d04ee13e809508da368c09d8d771af21dd46bd9097197e3dfc39b8d848eeb35fc13e8d79095a1c8c6be413b84fa025404980a30142026c236813b0fe61dd44018da317da334671486cd0e3238cc71b87371c692fb66d18bed19a238ec71c8eb90c7e425c400834b1f7206bc00d813f0d9e34ec720803905823352668c05d1b4633441308cd786963e840d64cd5887e13640714cd18f76201475c8c298e321b3c72d871f1cae433472c47758fe604ec04a80930146028404d846d0eea200e6148e551c62425c1a581af035a006c0a286ff01c6104c15e477584fa024c05180a1013611b46d187751c7638a484b834b035e006c84686cf1c811dd625b8cd1096e024c05180a1013611b46d187231ca6425c1a581af003642343ba47f384fa025404980a3095a128c4018e2900ba3e2c71f86651c7a38e469d90fb0fe619fc3fa871d0f66391413086e106961c3a401cda31006369a669c5e50a1133463918e2e90071c8c3a647758d9e397a3a6c7191cc6399439b86cd1cc104ee13e80950126028c2368da319e2200c6698cd719a204ec716874d1c5504ee1158775027610b47254cd199aa334402f836b19b61c6466e873719bd04ee053805d17da1dd472580350275335e23680a3100612dc3918cd699b304fc694909699a738ec714877519a5335e7298e2f0eea335a401ce551c6233643bac05d014e046c75c909710060d2c3ba81ad042603ca678c27d012a024c05180a11b4612b4678413b942a1fd43d9874b04c204ec694c34b035d33c66788f8b1a5236740e38da499e343d44e6409584e2025250ac03521ed02561408cf1142a025413e911299e309f41bb8cf0997f35fc3668d8097d3010c3288450942b28542da8be897db19943378e5497d3368c84f806d1e8a43f250aca15197e2fa404a827103c6444a512c3e90419285604a8be9197e28940988a14944b368c4368a25222e15045f64d0f8e46343a6c1c34f212d32fe03683771e8a32fc0f18cf1a1de367265fc06d1e8a0ddc87f4be99b462fa46788da11b452fa65f48a15007a1bfc2274be9942a00f487c4a15997e368c04a911117d2078c72690f5142a367c26f90e320062f9250ac06d06ee3d147b883751b06367450a8d9a9c9b33c46d0cda108de367a678c06d1e8a367c2428da697d32fa46784d5fa122117a5f4cda31abe44348888e4d012a368488a8be88e9b198c02f80350e9a43da6afcda321ea357c8888e4d012a02745124d5fa222025403683771ee2357a50ac34f013a) (ReplayFast.packedGroup 6 0xfb4106418788c61652030c061030d31c61ff8c709ebb0f8c7ae51298d4e44a21b0c47306c103d602e80f4a32f0f5c8cb51a780ae469a3d8c0330f61110624484408d73002c35c510f899e443a8e9c64923a5117602c845ca29310348a4519b8be2466a8d0c02b2341433e1f690ce9cdf0f6c73750c787d6431a289c4950a25218e019886282e705140b9508d80924232183c22f060d0a36116828c899b10c426651e987be46628edc3e323d546ae2f291e89cab019472a4f7780ee46aa39ac3e10e6938b603b8e2c9d530f5c7bb4ea79d521c4438c87171d4d205e0fa88169ee319648ed4be989722fa203cc0791ee148562029188a42708446cd9176a423176429a85fea33317848cc520f8bba0f6c2d285fd1f6e4652859c3e30bc61e4c7a9820121663da2829c26320a5483626785470a55482e1e98416a3c317848f05209881e044c10f52078cfe161c235510fa21e142a87dc3ef21f548160699146a4071d247df52018e9203a28ffc5ed0bba17f28fec38f083d47ee2f285470c1947e618483eb22393fae7f58218a3ef086c6288124986f029c0188c36a3eb17c40bc8218a3e7040c09c4f9b9f36105a8f8c1031eb547be2098740a3db0654205836ea3d7178c10151e9899e151c28751dfa3be14aa8f3c04d222d47962f4820ea3c71d9410d51e1817a080a8efd04b00e6149a883c5d90bfd357e26785d509f614aa281c4f50a0617521b0c02f0c7e0d8404391070ed10d86331802f0c7e16846af90d086bf0d841d8835ea3bb09a42774cdb80ae336a66ecfb119b9476e0268454a3b300ec32590d0a3af3ec412050878caa421a8eacbfb023230028d1c077217e468a8e9c327048546c632b91b0a347160c8d151d18a8a1bfa8e7c06f036547366078c1908e2304a21fc64b087d40660329018887f00ec21f507d8076192c8044f2780323c9a7d5c5450d6110fe21f8fab201100e601c81c320fa1eba80cc66f20311e2635880db0d6500e6325803883171e9c3c4818aa39718fc21f51c98e1a165a8d4c49d23513f0e7e1873285af01c416b51af809a46ba1bcc70d06f1471e32b844c85af07ec0fb82d7022947163fb90c88f531ea48004a0d93ea030c50651b98cb246e28e1cf632011117623a845c800306f400051bb80da010c8dd84a30c4e11428e0c04d02e103d6164866901e946fe33f846a9f3f047c5fd4e598bc60f8c3994c3d9e9e106a61cc7c50fd91a6e23d869a986f3e7c0ad4c35837e15a472c4c338cde1ee2617cc2f187211cc2448c36985f30bc61a847d186530e661e8c38a33f467c6074c3d88e230f28dec4370a4d46ee0fc81fb086a010c01251b9896211328dbc64d0d6a46d631486908f571eac06342538096094a8d6c657235946ce06189f28113195c04451b1896246b2044c4fd01110cf619e8170a35f07e40fa816aa353195c8d451ad89fa11328d5c1f903ee160c0d551a989fa11428d3c1c9010d42be0fc81fb215d46963388526900b428c3dd880508c1468e0fc83c7079607dc0d581b303b60dc23d8c7b10481468602a81b70101467e609847318351ec63d7876b0f6141ae338906a986317bc8bf4bff87f2106a5fecbff09c213745fe4bff97fe138c618519d8cc640a28cdc179042d46660618202a32f176c87f47d988361f643f551958bba39ba8c9c1a1034a00928c8c5b90b29094e19e8252a31f10d421c8508a31b102c0d384eea317102c0ca821ea313065c27751878816068c10f51858bba45e28c1c5dd22f23edc2fe51818bba45e47db85fe8eff1dfc41c517f843645f67e385fca2f703ac29750dba1b614ba8bcc3df0176080a8bbc4cf0a2145d67668c9908ea3bba8b9cda70a5145c62be85d4a2b70f4c1fc915aa2df05941a2516d87a644c2129c65b04a545ae234852ea28f0fb48a34ff78bb23dfc7fb516984c60dd28a4c70d22912e861c583851741459e0758138a2cb066c0f651638bce3dca8b0c0b3029a417a8afc0d50415457613782e4a2b71a9c7bb51598d563dda8abc4070e8e452a8aac0b30411454e2ed8fa8a2a30a24427514f8a8e183a8a6c5c90b2543e62f383e9041a101c3a390f90855452e1f283a1085545260ce8372a28f059410450b3829a42ca8a2c5df0e65450e2f383489c870a247215141828644fe37385629ca71ba4729513d87ca10aa89dd0111ed144e63a38612a26f1f743e082a8a26b179c84f513381aa3eba898c28905551cd635585df0e6944be03d8284a25b177c7fb512b899e1422894c3d310820ecc7bb512788320ec41955125813a0e8c0f751239cda1fa288dc4d72235099e1339052a2431d5c3ef50f78dea43da88fc55520854476123833ea23703e4058511986120d0a88bc65708a544563e78868a2271c0c40a51119f0e1cc2886c26506dd442e35290ff883243f67ba87328fcb1f9427250fb8bce3d2410680450196057401250f983c2184287bc2ff21cf0f7487350f58fb21e82877c5e70419397e1f78e5ea1d71fc442c4e5f8bce397a873c32b0fa6219439850e1874a023c0f650cf82ca0d0a863c2470681430e3b086d4a1671bb41a150a58a9e185284fc54f0c2542462d58610a10b16ac30750058b5611a40cd85949ffb14e47f84fcf8dea2eba7bfc869102617e27aec6a71efa416c1544101881e0402751c59b0c0139be0aa82009cdb3d4c7d44e6b8bce))) (q (q (ReplayFast.packedGroup 6 0x4b560c69054a5a714e45f952d18d96048a967c0e908263d6c28f8e00a59b118c26052cb81da0d52964d27323c14b1e2f88f50a58b092c1a252c3829a07fc05d8b6ea58302f47a1428b85161af416852b981da3d4295ac30b12a14ace13191eca54f059c19f529b87aa47820cac3a303294a360ed84ee832b480c0ca4ae1a4422b8293ec5c90b9e1442934c2a704720d1292ac23724ed485e7ce91daa4033d4c3c98f791ed20534376927ca1db0a4c1e6435583e63d343e483550fb92cde0c990ec832b06541714b298d4e0a241544951a0aa3d6a171c11705f506561718309081a06544a8833307d60f5c20e87e91ea642cc90081f502ca433c1e6833f0dda0acc92a4951832a0c248a4833307d60f5c20e87e70fd23d347a990b30f9605948678b3725351f2e95a8acc832b103418483eb03ee47b40ca92b91f2a0f3412a82210d760a44075810f048e0cfc90b815f02ce254401242e385c62ca43e5523b81ba49a2900caad01da2b32594c749165237523e5c2e324ba0fac1eb841d0fce1fa47a68f530f96059459b87310dda2676123916e8f9749741eb841d0fd21e4c7a982e30fce3d3495987310dda0f5c123928c85c7104c91d8413022e480417186bb24ba0c5415883d70f962e4429f841d0fda1df43b081250daa01ec34292a68f97045c90086bb07d607dc2098f95062a0ac41eb87cb19e23d6c2779147021e04240c680d7004a26744d6853f1fe14afe9398f788f97480436284130d760fac0fb925d0e9247bc8c487caa25f0494342912ea42f0fdc16992171fc54af6209923aa5770fac1e6833f049e40ea3e5c7cb0e1d4ae61f5840d061207dc92581951f2a1c1c1108247218e0cfc0af816720aa189437c5055821e415295bcf4f04314ad655692a315f12cde2eb85bb0bbe084410d80dd166d4ace2dd85e304362ab2958c2b117c14abe1ff821aa55b3d4c3995297861245245f185f1171a03b41ff821b0f3e0c241f5929721662baa085c11102154aae2f183e325420802086c74923dd041e0868106a553093c0b38344a54f091c14252a58b663722951c0ed07fe48fa950cf9d1ed14a7e3e2879696530e145c280ed16514a2e15683408f970f5c18686e1079a0d0c143814d05a21f2c3c9928aa53b412c0049048a5371bb439852998df20d0294bc3eb06124a560b2911ca5271fc47f152918df20d0a947c16102d200922c3c1f5099e17a42c38526a50f1be41a252839e9e0852940c38f070a2a1a939cf890839491e7a7841ca47b0fe41c78c3d23e92c667a7821a85630f5c9398bbb24061d2415880e9066610743a187e907860eec859928105f50cce1fb83f916310ac63a49283250e0bec39e83d724ba10743f48f53184e0fac19982bd079a431c158923c8667091c33c83d724ba10743f48793061a1c3c92380a30b5a0ccc8b7928d868a0534945cf7915ed0cce19981eea513464c2775287a5061cf43a482fb0612309c1eb83eb079a47e415e82b1218e48f443587f11fc6107420f895107f20e3c58c8a7523da057c0b38265207548f637691450e62175c91e8bf0a50b0e3c53a52838e92419c3a083c305f60f5c92e841d0fd20fac8599281848e0cfc923816515ed491e9238a9aa4ff21140388f5a85c70b8c4228075043d49f6123834494a72a740c28a52a4f70f241df8340820f041c012527989de3e140d74bd3950e2f4c0bc8b28925f24b4497863a96d71a9c5b552778616009293ac5df17e149ce22f8bba86ab0b2c1aa8214a4e30f842f192271f3a1cca937c85f1e9a086a934c5e90421499e1eb926708361f9c3f48f4d1ea61ccc2dd85e324d22b82936c6ed068d49263859248a4d7058401245879fd2175433f86e70b0e1c3a932c20d24ca083a14bcf95052e0f32934ca411ff22ab2933c3f907ea2ca292ec3f724b9499602280e2a4c7083c1068045209149867c4841ea4bf21ac3f8841ea4bb0fd45c2525b861a0f3292cc1850429495e311861f0e1d495639885d70421494e90d8346a4a30f347ca82930c7546f621c91bc8d43006c0d7445f88be1d24928445f88da117c3a486a1058209f4667811f18d91a86123829b1c0236bc160827d04de09fc6678c6d1b82385480d81190f4e341c805851d1d7237d222fc29b08be26344c4846d0e923efc5c6925309b20e541238bc51c3636bc13786a10d3e08fc21f8dc10f4e379c12c883b088a1b6437786f91c49494e5ee924f8d4a386a22fc45f0e92493c928cfbf05f5493e34e83d706f6107c3f48f530e66177c2f18af71e962fc222fc74908be0bec162827d04de09fc13b8dc11c3631b46d78e1519b61a9c3508f63047d4936057829888bf0f5c1bd846d0536107c3f48f530746091c13e826f04fe451454d8dc11c3631b46d78e1500ae1a8411f843f0d9e19943d38de71c02402c258849d1c1a37d42d0845e865f0cbc1e6524b88261d12924c7070c75491e1c78dd489a30a4c26852458a8a1432921c3f51f0d49063f8841aa47f17c410d523d8a8a437a91dc0eb1eb548e6076923782ee085291ac3d7225a213c43583b30fe21072919c40b079948c60c2922f8be20862916c6a50a723d548a2522b8fe247f2914c5cf0a1145163529144a44f178c8bc52258d760b32911c4650a5948867be85e31f3a45e290fc6a71c35487618490c6a4370f24161521985a2485e3e487e6a3d7) (ReplayFast.packedGroup 6 0xd760c285f106ba43d410c531590d21d8c7375313808e011419f50c7a612431c07153118a5e118c2ac530f87a60aaa959c3a325654c36004816aa6170d0c0258340a613004c00480e2a54f092c95340b7a6121d247df80b68b0f1b1c2c3530985da02da6b6c1771ad94c1e35b8e1aa60b044c90484cf0d8e43142958bd70a8a42fa981c295019a134a980c3f5082d0a7e14f872ea5ff194c3278344a173118c85c52fd82f605dc59e52fb8c6218a438747a18f1e1e8297cc6810e1d4bde1f086a710824bd682d872ea5e7068c0cf8024a5670c2495942e3808a011c1a240b7816e045c17d839f05c51a660578698a5e32a3c2d08be29cd31c0c73452e58ac217524a8cf8312a14b8e1e9841c8f8309541b742e385c61f043a452cb8f424b163c781cc8f831f040fa83ed080e3e545cd92e30512213c96592c521362fc4935c3ed03ea17a467888170d7249aa965d2e317361f042038b3b0d4e0a2442783e107da07d407683ff25ca217c4338f4d0f924b2c3e28215059621040ba8255016644bc7d78bcca5df188437c52e583e60f84399872f0b761bb410d879f0f861d5417e92c2a4d749ac8f549ad935226b401252c583ea3e0c2f489ac85c702dc96282e28cb70cfc32d8342a5b3102c1b8433188160cc2919c30924654b163e083ed23694b0e1a083cd04720a1c154526981663eba628cc5102411f063e08af6a243059c96247c18f821054977425984b2095c890505780de06a2570c04920ad1f065f081f125ca02dc1f2926925c60f7c14492d90f820bf4184828915c20fec3ee5269a4422d223e0c0bb07be02dc3c887c1258649a296cc0bb07be02dc1a0834304724b6496152ef822e02dc17d52ed9eea1072975d04b0012415a974cf751ed10dce1848372a5cb4b9457b52e78d161b5a972d2e30dda4a82971c0b716dd4a869509226a5b34a7c1534b8d8ce22e3296ac5850e894aee2ac8e009fd717c47f54f419e82049a958c19304414a5e231859095d708e457542678332099a944c405085549fe3a187410d864922936c3c3085506561f191e0816f065405b840717c148061f18f78816f480490180b6a4771b1c17252399b820d446ea521388e6322a900c2e9016d44be184836ea21b0f8c936509b89de01bc7ad501787d605a406b82089d5720047d8824497bb172c2974bd7899e14ba5c6c6730e892cbe231852688bf00f405240b7816e0654179827f0e920c5408b8e150d16117c5eb4aeb829a0cfa4c7c00b022926362b185d49313381470386c91c050b7e18583cc85af13bc96a8f5a85270fac1278169067d02de0ca8315022e0bcc5c680b704e60a4c59780ed05ae4ac494b8bd7108a01c43458cfe85af0bcc0ca8b8d05262cbc05b80ed07d6045c547898906120b5c1e6874905be341a16bc2d7180126265c680ed178a05dc422877980e201d46754293816e0654179898f052607dc93391f9061209940af910c852702dc0ca82f3151e09c4933874923de03a47fd909b17c616cc2d08eab1b2e06f465440b7832a0bcc5c6824707d60a4c59780ed016e2f14184837106de4a5c19f870d20a21d240378d06816f06545c68b2f07fe03b41238315022e44bc9588bd70a7e02dc57592010ef2212c092807b050a1a1436a87490d761d0a05bc19517ae14fc4c6898907d60a6c18a811722de0594376923b17ba15642ef86a51b461cb442f88671e9a1df43b0821502461b5c0be8181016e405a897c195171a2cbc07683ff048e2a3c91c879f0f4648043be876115d63d2c5ee86a50a7244bc36b4293832a0bcc149830906de47b43a481a7151e2f8c2d985a11c1948061f1920085270bcc3a481951316263c8f780e9242619e412383eb07920a44149927b067e1b84387863b0c9e0a1401f9288a4270bcc3a4819501d247bc33c8bc503ee0fac1e6830d0e1e37548c48387151d46d6203842aa21b0fac1e692bb02ce40ea863c00d035d065620a81948663068c886419585ce0652158c64d236a1ac20cac33107d6065418a8117056249fc1848395218e0f5c909886b0fe24b62909c6ed0e621cbc2eb85df0d3a2fc406e9212a4ff045c0ca8315056249fc13e8a9b25c61d2463652e380fe2faa93fc19524fd405e80d8033202d0dce0d38372a5c3177c2708732a50b0374940c5e921bd42e685c8590a4db3de47b4814d24d91e163c281ae8663480c198527fa5021d246ea5267882649fa3e5c7e91fc51e16185813f067d0cc60ca829b062a1d2461382471b5e4b8419987cb06f609bc13f839504fa107c6e08e1518da1f9c3208665005a015c3e487d5047e1e9c3d687b320161e1412f82610662499c39e8e2720de35d40d6856508c237d4292851b1a0e047470052679c421b24933433187d61d0c3a086bb0e020cc41e682bd050e333c08c82d086630dec18a82fd06620d7469c813d036e056a3e5cdd525024a1418490c70dda3f8c7fd87caa5c31d240ca82471b5e0a6c18a92e106f609bc13f839504fa107c6e08e1524ba31b43f386410cca015c3e487d5047e1e9c3d9825f04c2104c7b7c0e923de13bc7ad86bb0e0205d40758f6ea5c31d2461383eb1baa4a04942830908160fdc1e682871fc61f9c3e480e91eb61aec96fc0eb05a14b761eb8730a5b71c343a247cb8fd23d4c3f38f4d1ed21f2a96cc41f1fc64a1295ac3c325694b5e1f5921b067d)) (q (ReplayFast.packedGroup 6 0x29c07a54478c0a369aa22c5350d4a3f0aa21c3e9041151061fb841d075a0b42a1fc54101da50e2a1ec3f90bde3fd2a1dc3e10d4e3f0aa1cc5ef0bb6478a9d4c40927514c061c29300a86f019c0525435805a021281bc66f206d50ce333883aa8630c9c6a0542f80760912a16d2731e7d50ae29d854114414c3600a930ca8530f949f8842aa84f1694300542582ee0ff48be54238bce0842929c3eb048e494aa10d201214e0862a0fc54b0c1d507696e87150835506e80892dca833103c7d084ef031a041a87ec3d70d4e43f49715417883650562df8600a8271b14293505387a2414aa08c5ed0b3617f2a07c3db04010d8602c83608d7307d435c525987fa496234cc39d0d3144861d19120a81b0fa494451d3806e474a8cac3db2329502e0168da299af00dc66b515987c2456266ac06f19a933460378cd09f87176c7e150d787aa435aa04c58327f1320664084851945501e1a08d9b067d501600d816aa80714ac26b80e6a803004c00480e6a1af435c1014d2982be34a29ffc0ed27113e767ce912ca7fb0fe48fa501387f2404a957c0ed255d4fee7b8927aa7f301dc23553f78026002406f53afa75e17fa9eed3db19024f7465153f58c3e11aa9f9c3df04014fc61e183bb06814fbe30093ed8b7e107a9f5c01b001a038a9f4c14302d54f9e2618435088a18ea9f2c48d1d9548ce0fb9232a7c74a3c10653e1a16620ba9efc3d504054f6e9ed8ed708ea3be29eec47319194f6e240848d1d814f662ec8b9285c70b8c8244d298ac234a2897c19d225d4f5e89689e4a7ab3f5422687510cb20d129e9c64f0ca60d029e5d3cb089d4f46545859d17bd4f3e2cd8b38a79b17644d153cb87da05a40248208931b17744f0430b86160c344c653c987da49541a1834104624a3a9e3c3d717fd4f160ba917ca6ef104c9bb84eea3bb08c411982848d031a0482291dca78702f454f53bb8bde1d9410b53778826492c8c48f6727764dda9e0c309277f10341b74d29861634a2005c00b001204529ded24b082642fc27753bb8c7218bc387525187d649429dcc5db25d94ede2d18aeca76b1e4c8f453b39dda3c242408c9697fb2ff460e4311881a1c1c18853b187ee3e2219ac5a506694ebe7e38218a2fb17bc8be8218a75b02fc05d8aa6a7570fe458c53a9a4921d1219ac59b15310cbe19a832e8e9b0c243a653a7a4ae3eea9d2c16702be41529d1c59b17bd4e86235862b0ac545fe8bf8a12a73f065c2d68590956b02f455a539da1fa10729cdc5db25b949de1f681f51f2a49dc1e653998bde0fe41eb8ff4a72f168c511539587ae41929c9c62b0c3e1be294cc231046e4a629c8c5a5149d4bb61eb92ed25b94e1e1fc83f7270d479606a91e4a53318e43139298a71f3d4c896538d87da07d4318924d24b54e2e2d28a8aa7130ffc618517f8bde45fa3dcc6690f714e1e1fa8b0ca70b168c5ea517f87fa45fa9c1c5ef07f245fa9c0c3430dc2196a9bfc8130c014df62d28728a5230e144e2465b8cb64a429bdc5ed0ae14de61c38a128d43004c3505377832e0b5c9bac6370c5a1c3a163c3ff03e60b1a9b9c53325cd3e268f48f8925c54dc620591f0a333040c7d04e5381861aa48cc435b880a47c2163cf4d0faa1f7410a82c706b52f4e72983cc94a7294c5e9536f870e073a9b3c0b726cd4db6203913ca6d70f5c7a853698d3a4a129b3c6fd1c4a4d9637a8bba807300bc01c51b587d246d297ec4cf0a8a14228e7c399073e0c4a793c7c11e4e18ea4c7c067131e029282bd35b239d393e9ad905694a74bf4529430f80360c3c727536381ae4d860b18208a6bf0e9c6ea535d88da425a9acc36926b11f661fa87d8a6b7006c00a8114a03f3e0c80f4f279e4e007c08a5359828a4d5e374831286bb0ff41ae53498bd2058c9a44699831e1a6289ec39f22794d567d780b325ed4d4e0cd806703d91e863d08214a6a3101427751f781da47da98dc15515ed0a761ec829d06460c5c98d533d8d4e4cf2195c3d106554d3e3538ea8a69b03ac988534b8fce4b8a9a4c0d904154d1e16082fa970b2df41be8b84a68b0f5c3995343a612117a958d055256200929a0c67f203d4cfe14483d90ea94cf637a872ea6234c44295533b9ea61cbc18ec7c30eaa0c7415453398d4e0f847a993390b821cca99cc28907c21f0c3aa831716512dae3528b6aa66f07d47ca85e9102e133c7c28950a66b0e249308e6ea667147c86f5331889614323ecc37d0fb14cbe28f8fa0a65b16ec10047c1803a005c08a43b7876e0bf43e082ca9ccf0fec733532b8c7649243628744a62f0f8c98b53298dd615841894bc586fa4c025d2cbc5174a2eb25e2c38b07022f12188c31106e10ca617f8328895312a4052532787aa1072992c5bb1f514c8e23184c6a5930f54964532187ba451298fc38921ae39ba10fc51f043d1f2e40a87caa63b00f40704f798bc63de296dc70d21890a8615087dc8def103496d46f18de21bdc30e4ba5870a2e928ccd131253e4662153c31b054d4ab67f18f510fd216ec95652c587f24b8a3cad2c50f29414e1c5841a902b0f8c40a4699861e414a170c2e10d312156432838d10a94c6e3f1886b0e5d0b4e1fc841c859f0b4c1d982cea63321ac7d453158f3621ac7c64f79a62a3e3240ac7931ea63de41928f688fb31f6440a5317832a3e748a2523187fa48c287ac6f52541) (ReplayFast.packedGroup 6 0x51b61c9842a9f8f3f1ca1351f787fe47da45cc5a50b3622e2920c5b90ff1439e1c586f507ae3ea4873886b07624902a35c0d50a1551a620a87489ebb0a247ae54159eea2ffa8afd0eb0e550d0e1f28342a223104c8c449a38bd2457a274d1450d4a219c40784e886bb0bfc1c0870306b926161eb9110928f027c0f74891934622444a389850a6e50547f1434386120e4c1a154619f6e18024c8c535132122262a08888842f03ac10b545d868e07841a054518a8217faa1fc03511a1453e2f2914e9f3b10e421d8f9c864b07d41925389817e332a970c03511a93e760fb85d4923f1a94353891e985f514c6b447f9a5c251443fc8f9d27111fe6a1f8437086a3e7461787f925c2168c4dc5451a5c211c424484371f3a37b2a1fd2e1086e10d46fa84711bcd4f6e2f38610a71310dc21a93891d86123c75f538988fa11dc76652e1a5c23e7470152e1a5c211cc21a8ddaa5c310dc6f551cda7b611fc24a848b1d85463e238847d19053eae21b843b0b1d304e2448c8e934f14ec2a088d5134e21d24afc5ef07fa4eba46ec8b7026600d431986250c6e1d2437c89b911ba17a435889a30d4a14d470b8dfb0dea12ec4af8e0f0e3e0e7c6e648b78c66189426e85e90d62175c0998437087622dc4dc89a328ce14d42cd906d0b2221c439b8175277603ac5ee48b79c0a226635289a289bb00d446e4133806a04cc21c843b11ba179c2ea43258bce3e0a099c1f511b900d621b843509ba00d40998325239a304c2378878864b0c9421c843b0ff2226430385d4913310dc7ce94508ff310e421d86478c121752192c133086e37d47d5847110f23832099c8b7086e10d46f38dd7181e11dc8c78dda806b13742368437086a484c7ce80351bae37646ee848108fa316c6ed89b90c0220bc7a98f690266078c38f8dc2826700640089388806b13749098f9d08da0064970847508e211cc6fc8e0318c650fc6e58035016604cc8ed90b70f261e6c698882f10d618047b48325113100d626e92e108e6484c7ce846d1bf211c4701847518c650fc6e580190022332401a945d28c242dc6bb80a51a6235ac0da813d0c8e20bc30089b88c8f20543fc8646a8c313749098f9d25c211cc23a8c63026e37e24d6c5491359191e7a98f690c8e110aa2ec6330c4a136427186b11c1d50fe00c8011287d4b8626e92131f3a11b421b8019002237a46f6848d091231746f592e11b8a50fe0f19389826e0292970c6250c6e1be426e84371f3a37b438f8df0a48b3d8c6bf521389ba484c21b8435248a375c23c8ddca48b11bc2428deca4273e7426e4fab886e10d46f3846f1be93e76236862d0c4a1a42732c48d242524fe4809389127d330e7ce91e8932f08b411787548f2f0ffca1f44e18bc61f9472c44dd8f2e26e426e84e110f3518460a918f1c0113864cb84e1086e10d42ab887889c3265c27089a3262e22424d9c3e506120e4c859479789ba265c2f187970c0217fc2f785ed10e310dc21d890713664e7c26f47978f2e268c4cb8435105e1e4c7a991db1cb202cc34e92448f2f1e5c438882f0f263d4c8ed84e31cb121c626e89970bc610dc21a86010bfe16642f785ed10e2153443cc0a1098121c621b843b198621c49cf931710f121c698b85a510e1330e98b8894934f153466148b1817a39923cbc4dd086a37644cb87970a9a269a3cbc4dd116e26e44cb85e323b61e5c3c9880f105e17fc2e184e70a8a22c24d3c4dd116e26e44cb89a70a8a22241f185e3288a451435285c30fc9269e0598fab017a269a7d5c9970c6618947d549a7932e151426e88b725c207f42f548b1886e10ec30085ff1d4616942f789a711624e7c48052e1887210d428889a2916f22dca2e84350c12303c7c14963829a480245bc4351bb113862a8896289bb265c26e88b709c210d44dc8de7181e463e3038f82998710dc21c8cc2916f13842cc85310bc610dc21c88b70a6e4b8441785fd0bde241c4488cc3820614a245bc4e10bc622dc4178cc2916f14c421a918e89bb265c27085310bc610d426e88b71372330c417918f8f263d4ca354cc38b3214c421b84390bfa17bc48385290206150444848b78a62258c4d144e1916e14c421a8437098202844dc853103fa18cc3128011003e258c35880e109c2268a4b1c5e5231d138626e84e09133226405b896289c310d466184e11bbd330e21a8cc2916f14c421a9469116e20bc3c98f5325c251ae8ed8e5901661a7428689a2a8d351a42fa8531087610dc2c78439165e1cdc70654698bda17bc29884370872242c29481030a822252a33c59b136522de2f185fd0a6210d421b84c10b4a028c45b52e187c61e4c7a992e123b5137e2d288b689bb137c26e9216a8cb17bc8cc88f8a8c71bb40a692aaa8c3182c61386051f05463e21c8435231e142ca2fc69d0166485e90b8e58a8bb10d46f3545b82320202a2cc053023a124c042545780aa00b40de8086a8ab0f8435385db0e655146a288e031bee11e46f55453a8a635942b58df2a8a715a42b38d72a8a351446fc847d1bd1514624784771bd93e1e1f18f871cb1017e02f90caa89f016401581c3010d1fd63fa944da0161172a25c055037a38d23bac02f0ee90ce60258338a15318fc24690a8977f2e845df8381174d011e02382b9268304ac824433d886e4d02027c04f06795126014811f010938d62468e3481eb)))) (q (q (q (ReplayFast.packedGroup 6 0x16d427d84f1211523d6a26876691e300b402a808690c71a9c3528b4c8fef218c3fb944891d7015ca1a48c7814a00fc10848bd8c1616e2402c66f00ca2012341c683281122e60a18f8507760832385c547099e1b1c7f48587241a149c385870d116f044423548718bce035443889a2915f07dc2f390f1211613ba44fc2210b1a14b2448c3f907aa1774939820290e3133c2a4850f8a1e479c80147f98a823fd226fc46721b5136e1e483bf067d10ee00880d120fd10e69e892f0886f003483841339d3a1c5478c401f8a9a132200cc5dd07aa3fca008c0110266007c00c8749118d004644881331372137c00c8437087222e4008917b2705004626d843b0b5a472444881331372004426f88f911e214ec1c293ee8877136c8e48891026626e400884df086e10ec3fc858f0b221c040ba88b9113e23e4478887107ea0e142988601105a20e43ea87f11f35227e44881331372137c1fc917c9123004448381331372519c09989b90bde166426f8437087616440ba8f3d1e9a20b409989b90bb622dc2ff48818ade37aa312c3d52601004600884da89bf137c099801f28de1d2444844db89b6189226fc01f287d136e26f801f113e136c44085410c0220b47a685f3117a23d42f788af1ff2259c20680190e921d0a46ec54127dd227e2f984db117a520c30088390fe247f49cc889e91a30e3c2a088d091ab0e3c468d3ed284d18b62a0860086c70d8c41744db89b6189609989b889b717cc92084db28ca007c4bb85f30c5a189434880190e92388470a83d70d9a1b247e148bd803222f407444db8a9a136a463c7430e7e10349ba48c1881a1d0a45ec01f0e9122e609985db137122de00c8437087214c42934633880218ca44dc3931fc918de2038744803f0bcc00f40359b7e387c1648d04803f007c31b84db0a6204cc4dc889b006a230444cd45510f321a440994268c670e4c6be401fa8de21e409984db0ab2007c48f86250c661acc1f4926511ba386a43cc4db2266153443c4895905e22267a9945490f304cc00c84370ab204bc09a887890eb0e848b7463785f218cc31686250c6e0bb443a83e900223c9ca378019086e007c5ee926490eb0bb417c813313720044a398875006a1e5c4634011803200449bb4875806a21d243ccbdd1f591ad62ed856d9efe515226ec5a50bf9136e00c91bc886b11e42498c7c804751848ca40198032484c09989b90032008c444948328de269a011c133137200642988023086a269c26d88bc886b10e421a889489b704cc4dc80190a62136c2cc8437087210d436386ff28de03ac46383ff1862175c2b64023826626e400c853109b6166421b84390d8e14a48cc93cd01d614d449f401989ba006435a88790045142628488991e661c5475848998e221c7c75e45099d763cdc38c8f30804751bc48f8e1a80331ad400c887909b6008c303874880473e0c60e891f03ea3e7421c84350046142430589b9116e226235ac8790d6922664bb88d5290223e235ac6330c4a1aca192c5491c01006600c84dc8047004421c8435003e1424288855301bd0066a378899064a0fa4203887909b610dc008843b003e00642dc85b10046038c10481d503c2165c39b842a804747241f481f5080e18cc21b8023002210e431b801f05e20a6429483cd06264d048a3401985f2007c319887903ea101c1f48019079a1b1c14c401988da21e431986250d6a2264192840709b618b421b8023003218dc17691cf204a13bca0688b90e6e3f3448f8ef11c3239fc85a8e9c913351bc192889905f2156244cc1f528de0c947c1854d113121e6179887891733d9c0d385b29133226446e8558913351bc448c6330c4a1ac444c8e1a90f321e419289b909b61664363946f05ea224243cc2f509b621e435d84db0d8e00d446382f3137221d42cc88d10c0220b441c87c90fe2510407580ed1f4222f245bc62d0c4a10dc21a8691233d22961ef8e5290e310dc21a8870912b17a4a3544db8ff2136c45284db0a8a136c45b88951bed22de09989b9086e10d429888b709820284a41946f006a269a45bc7f9114b51bc970456d8256142a26dc13313721fe426d89910a6204cc4dc8437086a1304050888889b7136c2b6851f112b04cc4dc87f9086e10d42cd8e010e6e3eac45c899b10e3028c260456d89b604cc4dc87f91f4215b447c859b10e115b6363813313724f3426d8fa10ada10e421b85290ff217bc1ff88a50bfe20b47a6821b01da166c44a48a58d8e3e842b683ff026626e42f78437087616440ba93ae8adb04cc4dc8437087623ac2cd85a5129a22948e48591126a05d44af44db826626e49e686c70ff21aec21b8435183237dc60b8deb1bb63e0c28f8fa119fa383439b8fab1c16136c45b893889b704cc4dc860110661d844168f4d290e240448585ed0ada32fc26d86d2a90f04cc4dc87f90bde0ffc07682190ade22564cd854d11294c9e1fc9326911314d4444548587ae45127a7d3fd1e9e2ffa44dc0351135520e2989024a9031774a4053998bb64e62a40c3d52879409621b80190872007c8128526a85714d4a15547f890231faa3ec80f1065490623692408b7f16fc20d53b5a76a20baa3dc3f70839472621b843b239151e62ed9410a8ef0e1420f51c9833a4722a3ac5b31c1951ce01a88bc9cdb39b4417537fa6fe21a2a38c5dd10a151be0fa85e91f05) (ReplayFast.packedGroup 6 0x2216313800f004218e4118816b250d21f616e88b311b121be16e88d911660b7446c8627001e008431c8237046205ac37c834706f60faca51892285bb0b7443788d910fa0e5c442837b0b560f5431386390df2178c20d87e90f2608040a6949f1246330c3cc899f223e2232442c3f32312522243ec37b281a0f5497483f307f24624481486f90de0b742d5800f004221f4140817103dd21f62d586270c721bec41f487787160e144a9486f84660b7494c83bb225e4624a4488d904620dfe2f183d5083a490497642dd86fe0b7446c4383927623f4076888485bb0e0c1ea82dd1f0e106c35287e90f263d4c7fa899e85bb0fe416e949729110b761fb83f50c5e18e47b38fa10e1e24cc16e924a87070dec2f1838507160e0c437829b10ee24c41fb90fc90ef10541ea862f0c4e0bec04e91dd0d2216bca4d87e91fc6250a437c383046621bc48689291222244c1fb8fe327823d9c3f3817511ca3d34917486f87aa0bd443b896112a621f47b39419258e23b21c1c38305ce21ba43bc3eb293121be11989291222244c9e092b302ea23941fc85f1256e4c9a1c1c2ef0bc643f491083f910ee3d9c43f437f91b2178c1bf83790706255c1c588a907d62284a4e922107ee21bc08088a292af0e0c46c837f06f2178c4ab91d507d622848cc90b510dd255e92f8f68870723641bf8379071e3de41c183eb12ae466443e49579ef24c5c20f8957113b50fc3f4438391b20dfc1c783790bc60f5420a862f002e008431c823107e2466420f87e90f263d4c9008731029a1bb41a282fb072a1c3c0d7924b05ba08821bfc021002e06ac20a8383113a0dec9df837e913b178c1ea889d10d61cc4a3991d507f23d3c98f8960913b0f543f8879b17fe480444e815511d90e0e1c19201029a52843768f6910d61fc420f8021002e06ac2f1823306f64f04a4c948907d60e3ca4e43838042005c0d5841504661e6c4358e5924c20dec9e0949907d60e0aa50c231068a527c1bd94a107f22394a51d25f1ef952862f183d5293a106c3f48f5329423d3c87e88e4a9433df449448b3a81a22cc955549f846e08c485d549da1fa2282920c6ed0fd249041a24fdd8a9e3f72a4dc5e3046e08c47a987311cb21bb41a083eb223e1a9c8a2891aa93308dc11894638682518c19f54979ece240aa4ad3ed282148e691c8e26a927176ca0ac3d7071650547d454918bb64e6ca47cfb528215236353891287071a9c1c154678bde3fe2974d2e908351c9e2d087030e4d0de60fb9466834f102c1198237034e0de2a45cf5322a552261fc83f511dd521e2f785a52907176c2fe48ad8b4222b2a33c4131f2922ce459946712b543ae20d90eb0e510dfe1bf94828707245445083831225520e4a98965071222aaa3ec3e1288940561449014a8e71bd4476546f8d4e1a9448d546b8d4e24b293fc5e524fd519e0aa88d8a5b308cc00b8021046e06ac96c81aea8cb219c43587c50fe24c3c1d98418a8c3451447e51c59b5e375419091c4917f1a9c45f544da0820d22a1fc7931ea63fd2a1ac51b0b29471619192aa915b17c40bc91c486ff50d41bf837d115950d6454838312a950ce2a88614a8371c546ea541991da03b449851058fce16ec882540d8dea256a9f7c6f51221475637a88a89817302c8ea827d17ed4f8e38593d18b5e453a9d5d3ab083d4f361e98f50a48f491c10c53c9980e0a9460e53bf846608dc9df53afa75e3a943898eb2a75f1c5438d8f24a7531a9c35289fa98fb463c63e40e18026002407053a588c647423cac79524013db60c283810e060ff47b64c3d987a08629cecdd31b921c5c6e5522ba45620e29c7c1790b3a45f29bbc10304414dd62098fa11322133c7c253418bb20fe4995c6ab24a94bce41c87f125c5441e29b9106a5e314dc2ec943ca5c3103c8e752cb82ea085295ad22b10d54ac69c7882e8eff1dfc092528f8b3a17f293fc5470c2549de07b8010a4d70fa42f38e5b24d60832939c7090e0a18ea935d35121f6206a932c5ef255d49561eb939ca4a3101499b52498e8e101c3a05241829a1e4c90052139e9a3cf28f3d47d09c9473e7ad801109dd47262a58614a38b0fe49658218a3870e3c1eb8f4ea37b1bd41c5941aa3731b14361863aa33f121c3fb5195805a015c8e18260a32702640488024a2f70afc7ca50fb815201140084da18916368286dcf5b0776083a85ad26122f141fe0db88f0a0e3014c014945aa0ab37fc682811d18d540ee1eb82d2986f480461b91daa04b1e4442f8ff49fd3178c86b8fe91f0d142e22380d90a153fd68ed8e591fd302cc34e91aa9f9b17942aa86129f871354361852a9caf1d3438740118022395a7d6c01127513eae00894189f3b00449f14f9b80224f227c1c01124a13dfe00892549d7b00449d24e53802249da71fc011251d342e00892f299ab00449584b3780222cda668c011265526e6008926a85af004416b49a780224ad24cdc01124fd042e008810a9323004482a41078022041a14bc011052d25de008924892cf004487d494d8022464a49fc0111c7d24e60088cd4926b0044668491f802240ea31dc0110c7500960088024921710bca1949078cca015c016890704c2242c1c38086921719046858768920f015c320802d0f6a1eec7d8876b04860e34043490180ae393447548f9823a40a230dd1c50c35076e0ed84b12372)) (q (ReplayFast.packedGroup 6 0x335e8d48e1919ae0a946768ccc99af01847098d37006e095441387a70f66097c28d86178a3a00d2289ce691ba6391c0308e131cd2374c7fa8e0b0c2e31ac69b802b184219048378dbf00ae144c66b87690ece05d47d887b303ce090c130831506960e9c2148e26a0df39a4808c26f1ba53fd63328b289cd301844d68e128fff1ffca274e4784ee36b2594c26f1b7d185e30b8e0a8db309f46e9461780c2269c70940898e3a388a041c4930a3a37fa030c83b1a6e1b6404180891bfe341408e802b00a609fc13d82731ba636b46df8e69064202043b480611f6235cc12190750c2e37cc47cc47b11f1022641b827f199a374c018828118d639a413d82731b5a0c840444083810620ee1408c6a8107382c36c8d051a6e01ec029802b038a09fc13d82731ba607bc6d68321011237fc82a8491010620ec3b48df31f62128412189c90c8a2ca409c40899b7e34140298837199a516c3b487671f621ecc11e824304820a6c30b8e1904be022401a483b80a6020c3b3900b1d7220ea36cc6d900e236fc7238fda8db31b647edc27b1b591b6669b86d9107709cc6df46d98db237cc28e87b91bfd1b661408c6b006e08a43288c23085e19bc3dc8dff106e12cc666851f1c3e3fd484c847f1c1609fc6e990111c32191415282410d2646543d3883b069e1b646b98519089a40bc7ed5011896613f46da4ff583863e7613f8dd29c8f0a04635802d0ca2002403780731ae637cc61a8e471c151ee64808e13050231ac13f8dd31f3a11b423d84911be6382c7a285252142160c2b28e1f1a6e1ee46b94f9d9202384c13f8dd3050231ac01680571cd2021c3b390ab1edf1fcc6f94e698392070c70590a11a6d24064808ccd015204ac84686cf1c3124060758c211c9a31ac249811f0d9a2402732c9a71c15393613e8dd30e46382c725d0811b531c7c7114d6f8a3a37ca668cb191c3d31c62928d04965342b470c4b198a3637fa4dac51b1c3d26be8d88e18935b1c8c70549a784fa1c8c6e947f78fee00e4666899fa1f634da4cdc5db0dea40447d44971871a1bd473188c292db00bc2458e4a835f003400481ae92d7182c25d85b692cb0f8492f873292b70fe4971910521f9255e1ea87e70fd23d343c98f3d03760802285c5e90a15254623f918e92871214732489b8bde31c219cc4011135074e0e9833880bf11e402f49338c9650ba268c6ad09a10c761ec831c853b0a9414e4259845609621aac3fb06a924c684d9278876f015c72643b187620eda481c1f712a10c3e0fc830e91df1a8486348c987da3e72185c3cb0615230e1ec933c8fb30f443ec48a1881a334243fc3871cd121be1f08b288f830e8c953470f846e269a336c40d133516fe26785490a55150e27792771f410d662df85fc834f08d411b8407079904be1eb8fe30fd23d4c8a287e71e9a309c1fb8415058a18bc31382350c7208dc1ac8213025e06a471083cd0a86341c336838305f63d2c7c181a68cdb0f5c8a2800f002e008400e870f0cda38049cc854f13591c3e2eb85db213e26d2336d0fd25ba4d143678e1504fe0bd438793ee8a87084c1198dc1002e0074075851f0a4a045410d8e011bea045c09685ef0a8611ec636412f84263f8c3f48f530fce3d341198dc107ee0b1400b801d0592341c10d81150b7604bc9a286cb1c010d6661383f70c4e08d431c823705b60d6420683cd0cda0d946ea870f0df6389443794728e1f08c41f6837f11b119b620684ef12050b6e3a082db0e7d0d667f187e70faa1f241198dc107ee18bc31c870f1206104c7d084ef01d2065c28f85250b0a22847008df51c1a3dbc23b909686a308d46138237079a08c41f483e5118624c421291c4858f10444a141a985b6388421182db046636f41dd801700421044209840d0e72387c163866d06a20d646e78d6f0352074c106873d8bce1d22336c3f3077625941eb841d0fd23d4c8a2896b1e96479417d42c785b60eec39c8e1f081a104c20882311b5208cc6de83f3058e373c1a8896511920b74a4c8971064e21f2163c74906f608cc6de801700420b7449b88f312ca23341ab835907c6178c6b782c70352217c1d18fa910f90b6e39d86350c4e08cc4998e15081a1cf416d86b31c3609fc91c948c85b708cc6e082db0e7a389c336840d082624cc70a82311b5e0a6c3e08e1b0c8a0a0413f8c6d247246523e0c2c1199e23bc63682f504661f0413f8d072472046443f4933846236bc1198dc105b6101c209840d0e7a389c4778c6d005a255c4ad811705f61f0414d8d07104e04743d38e010fe6146c6fa48ef846625b43e0827d1a0e48e443f893301da23ba4b6c2330c6a189c17a827d0d6648e4a468e1a92c31c646ea495b846236bc33680170042015c0168957010a40a43b38df50f6641bc38b8d751c1a160c0d949578902124c6fa851b1c011eae01987ab201125562d7861486570df417f832a92a70f541fc85ef2902107408d8b18925317bc93285410ec9244e20883cc91fb0f54a1648ed87a64ae21edc3db23c1061e2d48186916716a4a0f48ab8a724b0494d48a9a05e1752451c3d125e1221629a9480864f0f8c2ed942d064e4bb243ec1a712a921be119823706f60e3c8f691d4834f256c16e88d9136a50341c585dd07aa3e34a4992e910d2240c1fa881312da50440d389ae85bb0b74437888510f922861c783851155) (ReplayFast.packedGroup 6 0x1560008de5007231ac01780291c2637cc02c8e35219620047dc8fb12396015435488271b5a09dc1358dd31b7e0e1c84b4055806a151402a404f80a631c201cc0291c2600e470c813b04bd00e613c8dad02d6387c1388dbf009e00a4709803503a6388c38e8e0b095a00e20e9c6950002379432a8fa70d620a6c26c843e827700d4014813b1c2505ae0148e13006a1b346ff813b897a3992044c0291c2619844da40559c321adc0008de505360aec83e8dac806b00d463580291c2600046f2805501073ee485440558f6a1da401a8c6b000237940148e130c7e0154705871d0e46388c6e98e271fea10a40308e350c3606d469b833b04de0e9c6df834b04c1018602b8b2880ab1da40008de5006a31ac0178e2700c206d4043805700aa01646df8d730d0637ca030c7690052384c34380831be6022470f86cd00c102260008de5006a31ac01780291c26149468294591631020e40080011bca00d422e8c6a80c322f46ff4035806a017e1388dbe806b00d401bc2791b5900d60148e13006a37cc01b8e190d9e1b2466840378052384c01a8df3006e017c711865500021ed413e89a71ba6382c09d8d730b060764a0481db0b6e18a401e8fd30d61017e0148e130e3e1b62027c0011bca20047dc91d8806b00046f2803b0052384c31f827d1ba600d440088071f621ef41218381214500d60148e1300ca432a014c83b1f3a3f6c01480350ed200de7dc803680733ae46f94037800247646f2403584e636fc02b80011bca00a401c8d3706f600bc03d91a728ae021c0428e0b1ae606d409f90751be600d46ff90550fee003c96c8cdd0aca200481b403584e636fc0008de50c9612ec68882431afe0c547d18e22805309cc6df805700023794017846d08ea122c2438df31c1637fc33a90750a3a35cc6c0834f1c4635fc3d387b304b6146c01a40018052384c000883a805300047268c6a800300a46d6800104f6384a014c0370002384c328804d005236146f94029805236fc00082731c2500a601b80011c26194402680291bfe12cc2294029805a00dc0008e132142382c61a866f1ae623e4682806f0f71000601b808300023dc4711802909620cda014c0011bfe018432e8dac800300a46df83b71be6020c236807b009e37fc0308dad04d209b403880751ba6341482a8d7300be409c0004061805236fc1db8df30cc600b447c8d0500e209a2027c08308da00dc25884ff09fa382c6668e19009e36b43d881b5037e0b646b9404f89f613fc04184b1005236fc03d8037009a09a4136801500ea07b442b816a8053020c23680370cca00a402787690ece3ec48058061011212c424e84ff09fa382c6f98ccd1c321a5c1208d7303a636b2044c0291c8e37fc030804f0ece1ecc66d82c50ed23ec4014807b005a209c480829b0d9e389c70c84290a0e04e417d4061810600dc7b88e230e3a382c24f84b10cba37cc6ff80611b59013e02b808308da01ec01b804f1b5a00b44758087036a094c2588e0b037e35cc04482d9827e013427f84fb10ae3ffa129cdff12024152027c2770053020c23680371ba6241c6d6804f0052333415c82531b51013e01b87670f6604ec38f8d731c4604fc7b882531e96013a014c02900ae11b4a2491a71bfe12c47054269876e37cc3318233010611b401b8c230a26387c33e82d904de09ac6e98dad0e4600b470584b11bfe23e46828617022e047c66690fb044609a48254617805a4672289c5131c161c8c80840899ee20222289c08309621b346ff43b7a022020c24f89ac810700dc6cd8e230e3e374c01b8d9b1c460cdc01b804d184607843a891170106386219bc71d1c15020e12f808309e213ec86a425f8d9e37fa041c04d1fc21d440b5833709fe13ec10740618cca00b48374037806e374c0308e131b52097c0418df3006e374c28980611c2634dc8408c6b1c561204a2787a91b59097e0418df3006e374c28980611c2634dc23684b718d601643ff40838a26127c0418e2b1b59020e28980371ba6018470980831c9631aa0edcd77281204dc33d8dff03171b3470f4083831600dc6e980611c26020c6df8617120d020e01b8dd31a6e01ec0308e1320021ebc3b58513093e308c71680791ae615eca2b91a10106045c82a851b0a2a511c6af8558831700dc6e9851300c2384c69b86630cca19846f98dbf1c3e127c1358e2d00f209c416c8dad1ae615946358fbd200201540db813d0696062a01bc0611c263fd45948d3704ee36b4734827d18d6015c12f8049199a00dc71191d30f4e1ebc3b594491c6237fc68287f31add00de12f8049199a09dc6d68e6904fa31ac02b85131a6e308c01b944920fe37fc0ed8d72806f01847098d37006e1da47d8882704820a6c8448e1884bf09dc6d680611c2639a413e8c6b00ae34dc01b85131842097c6668cd71c461964229849f096237cc6ff869b11f20edca244cd780ae34dc28991d30f4e1ebc3b594491bfe12c466b8f6e84bf09dc6d680611c2639a413e8c6b00ae144c69b90991c46474c3d387af0f661dac12f88eb058a045c7138429268e38643678dff0c16337a84cc0611c2634dc01b85130cb2115422984ff093e37fc6f9906f920223e46824e6984ee36b430b89af84fa31aa30bc46d00c2384c12a80570902124c6f98dff19ae012428d8ccd135e1e9c3d9861704bd26be2898241135d))) (q (q (ReplayFast.packedGroup 6 0x3c8e742c7801e49aa160c00f087500460078010857f003c7d642bb801e3eaa14bc00f119109de00793e684df003c80f426d801e3af2135c00f1c7d09a6007833c84bf003c685425d801e335212dc00f166d094e00788a0846f003c4dc4235801e0b5a119c00f120508c6007866c8217003c085420b801e2642083c00f020d077e007897683b7003c4a641d3801e259a0d4c00f127104de00789348263003c31d4025801e0092096c209077613ba010c5a51fe500761f691e4802f0f1c3a1400f801e008493f84cf003a152412e81170c6a189c119823105ea1acc07a8dc11b5e380470d946b0d9e14ec70a827f05023754636801711d604ac3b491d7199d005e1188daf005a189c31a86b31c36191470082331b82309c00b8d0700ba1b2c0d48f9505b60fc4294831510ba38340e48e4080bf040c86d4021801e007431a86270d62386c17a946e801f007417a801d025a008412e801d001e189c31a86b301ea017a010c25d003a003c31386350d6603d446c89150d4e008472c40f58a920354940402190d61fc412e8021122a3f8c48640218c4e18d4359825d001e0f8401091ab0e91008643587f110ce1f1405982ab22620ecc20e8936801f007417c801d05ea0074098812d28de003c48a897b03be0f848a280b310ce1d843a4801d0bce0d2472d905f07da076c9b98974801f1d2407a8131003a466412d83d70bce0d2409b83bb07da008420c800f0fd1008631786270466005c010823704620dec43b828506e20dbc34885850b5e06aa007c01d0bce0d24a37862f0c4e003c01081d30166417c0ed869123ba078442b41db801e00842d7816e83a73d4c3e183d703a504de07a8131003a179c1a4854f2332096c1eb946f03ea396c7ca80b302561cec296813723ba0dec20c87e90f863d4c0e9d145123645b449d41378c5e189c25586908263007417a801d203a04c416e812d03b504c600e825305de077a096c10503a503d631a862701ea1ac407a801d026204b408b86350c4e08c426c8137180e30045fd8281014e306c32087ab05361aca09bc0f5003a04c409681370c6a189c37f820b200643a4359873b22f5082e313902081eb0074098812d026e189c07a90df0a1a408487140f5803a04c40968137046a08c407a83c10ba646ec1618bfd17f64f2448d40f5803a0bd412e801d026204b4118946f01ea0eec8f8820b07e2332c12988d903a609f412d837e84170074098800f00420fb439e820b013a05ba07ac01d026204b408b82331f2a332c0d48dbb01ea340212ec2f90039096e1fb83f911d1094e48a88cd018625ea0efc937122a25ec14483e10d56417489641db8c6a18bc3138639131624bc4d4894f276223820e9c233046a104491d41a78d4e3d5a0c5c41f1eea230a0b5cf3b02ee4a0a097c5ef2571020e2a0943a80a7448c20f401d803a04bc041805300bf0b743a440538106260200ec01d0106223431a862f0c4e18e40fa83ef1e961ac4029897b0d4a3e541bc841111e63c9c49b80ed1a01014e00e86270c6a3d2c358805301660fbc0fa888d00be0f5c1bc8f9507e606a420e87e90fda3d4c3be914528c224ec1c192d12559017e00e83ef03ea017a097c01d010622340b5812f05ba233498b927f12f504be9b385411c0204bc17389370f2e23cc99780e8825f08c46d78c270466370431786270c7208dc46c812f058e3e5415e8f83057e333c43e8e1b0482471419387a706f60fd43d9841f04ba1fb43328669218505ae041801d0c6a189c0fa83ef1e961ac40b5812f058e3e520b5d24f12f5007600e89228277219443587d30fe2449a00ec627010604ec31c8235003a0bec2088017001e394c37d86a70c6a1acca068e168277020c17d888d02760b740b5413b827605ae48a9221119904ee46c9221125a1504a40813a8107020c1f383e907ca109c21286270c6a1acc1188e1b0d4e22fc8e289108107069c31a86270106307417986b2810707dc04186a705e6239209dcfc111c9020e1768213080e223431a862f0c4e18e4793808301da30047ca40898b5e507a041c083129e15042f7943b05e62432041c74706a101863a48e1a80bf18bc3138639046e104414b405587162612029c23504620fbc161404f8bb6495201cc3d70bb616948324037838206f463040358b52183a014c713000300a470980011bca00d42468c6b006e00e46e98035000237940148e13090a37fc2398df301121224705848d18d6013c0ec81df1ae634dc80087a70f6634ec02f404f8072374c01a846d000237940148e13090a37fc2398df301121234635806d0912382c13881371b7e42dc0528d37001a40043d387b31a7635cc2c1851d1f2d00e60148e130002379401a848d135d00d60008de50052384c01c8c6b005e014c6ff80350ed23ee48e58775142a136470c8ccd05821ada01ac029000200e401a8053098637fc6358e1300aa013c0c54055805200d4000803900a6130c2648c6b00aa374c6f28e13289635cc2c1802f1bfe51646828087289206d40e18ccd25b2267a02ac03918d600a4000805300c237fc6f28e130d9a387c02a8029006a000401c805309863794635802f010a149482a4053807231ac0008de50052384c029805581061da2029c03918d600d40148e130002379402a84a50a3a118c2328e0b1a0a014c2208e351a6e06d40df8f8b1ae5) (ReplayFast.packedGroup 6 0x176c24c412d825a05740b1890501ee3e82096c05f086610bc4db8905134217b440f8209025a0fbc0ba89250ae63ecc896481f8166034406480d3103e096c9bb481f885a10c4473872311fd03ee86d80f781f603dc01243b5876a15da3d8c1f30f610ed624c85ed0ffe2414678934912ba0f741da880913050ed62ed8433086232fc1da8ff29013101411a47ff893207cc2f687b1886210cc2ed8cbe8aef15dc45a45d381f6461a1d7c433086217f43d8882d075e171a2bbc5d302f215da3f9c5db291e3ea23d8c43308620d641da8cbe8cc305d49a889048ba7126421784330bda15cc41088312905126602f89b6832b05344d1412782ea424a02fc05f13064924380849911b6178c20381f10ba6455c4ae8195132a049c4d88433085e1bf42cf86f50f6224142f886608f63049c4d88195132a167c21787a51ece3bf44b7928d07023a5a2e9c49911b6178c7f78747032a049c4d888b50b6a174c30a89050a3e206a24cc127032a1d1c87c85b527b5049e3f9849906b6049a24cc9050f6216ac45a87f3085e49243a38ffb0b0a16044b781771ac9049e4478195132a14fc3d88195132a16642d588b5093220247a9879300fe1fcc3ff88db1cba02cc09347ff916a178c737920123b645e47b48e5912ba053405989250fef1bb434e92528f631ec43f9c05f13051ec63d8874727b51ec621681950f6213643f987471c1a379c6da844f1c2a010c24a8c6c8fe71fcc3d881950c6a234a3f9c5310fcb1d1c30a47b1a29e268230dc873119e0d6c45d405f8c36017c4d0461b8c3616648a7470b8fd24c0230dc7b1120a1c2c30d47b1832a1e943d883508f732e3434847b1832a1e943d8868b085a10bc8a7854723321b14447853f1d7e209477747a59f4214949de461b8bca10cc21888db120a07c42f18547204a1e94842861b0b8d1c2e385838f07162574394ccf111691c2e1eb83f91e961ec4345842d085e1c2c394870117fe1fb44068761092e14fc49286a70da21aec3a283bb23ca223a385cf4b032a21643f8886124161c2c48747b1832a26523d2c3f91fd20e3c45a477ba116453a3bad103076d1bee9a4841304691b363a88e3b28450b661f78f490196083406b82d88cc314b471e4499885a10bc03f849889db113c226800927e9049e216842f024e1264405877a89cb010c03680a480bf017c270c3f90c510b5e2f383ef1e92032c10680d708260b5a02fc66109c2065421684310d4a177c1eb91450df6219c40784e509da14cc05988d31106179c02f4661832a10b421888f70a661dd231ac42d086218d2270c6cd0f4a10340fe84d9032a1a9433086fb09c247c444147a5832a25a435284e08d9b17841fa869a8cc306543d2866107ae065421684310d9a234c46b91450d4a14cc3f246cd8d9a3f8c3f48f530d2d1b361fc90fd0f521a9448e893d05d61b3444347a987f24952270c42d086214cc27047a5885a10c447b88ff117614cc31a46179ea652120cac617120a46642a581948eeb0f5c2ef87a48e773e341c5925e8df70f5c2ef87a88d9b1b344d046d984fe09f426446cd8a721b321d5c3ab10fd0656447873b0b3216a42d786d9032a0f5c30b8433085e241446d88b51362104c1c79093213605d420f87e70fd220747a98573228a16ec4d08fa9046e257236cc5af032a178c37d81f7116a1b641c78f79216a2574492889d0ee91b6636c89a08f5310b421885390f4b1a943f291448eeb3f8c31289451ef625ba39ec309072e452239dc617120a1cec0ca888f03ee410c4d0923525361e4c3cd87e910d63f8c3128f8d12de24944a28f7b12b91cee87888da832b065444786fb06b6260a391d12d0d56219c40784ec832b152c4c181952272179c46d46fb8c2e24120cad2490e021d1c30b91390c2a17942cc85a9032a15de0ba909312090656219842f134226c42bb881f0f26065236cc42d086214e431a46cd885a10c494d85e1116118e61c793c68ba707cc21984310be216843df881f0ba518a62ef869a8c2f18e430b862923911ac62f28fc88d2b0f5c0f984330862171c3f3885f17fe1c8496e46298c521a5430b941f0bae172c2e4914f0a960fe434389a50d371a9492a4697a68a1a944d046958c2e507c2eb83f907ae07cc21984310be2171c3f3885f25ba1c8420d4687965e1cdc83646838e1a1652314c6290c2e10bc4d8867d88c637aa336c46311bd19862f185df11ad18e631c8747130518ee3528e588c73185c8e446358d4a1382314c5f103e610cc21784310c521efc40f85710e0207cc21884330f9e21a43df87e90c6a0f5c1fc941c8c6b49244c1462f8e8e1842314c5d70c2e507a313c6c72419185e2d788b50b52185c4d885990be2174c41187a527fa189c2eb89830bbe26842a891388c4f17c40f9852c8c2f16a430b861b8be226c230bc81f0b3226c42e9c433085e05e42b9454387ca40ca197c2b3065d14b621884330f7d144e22b83b68a0f0e141c3838114f113f61eb924325b912e60398f448957010c25c9108893b097c27744418cde23d4478443f862a1bd437e8dd08877133c2f4820b084b07d445c85d487e30fa492843b78a8e1bfa1c1c3ef041d0de61e18f9886a3151c86c434f8a82460219ecbaf15220554576400f801e150a19dc00f21f50cde0079192864f003c8dc42dd801e49ca16dc00f26e90b6600792e085af)) (q (ReplayFast.packedGroup 6 0x1504300882f0f26489c5b648218a82509c4178f5328aa0bcc55e481f8b4a0e344cd480fa4b6395a20bd45f22550d0e1ee9444825f28ac1a1812f17c6105c9018b9c882f2a7405b8bbd07120f5c59e83f9082e1f9c3f48f4d1ea64c94957412f8686480c59c8a2b101e207c1eb812f1731207e2ed87231715203e5468a7307ae04ba405c95311210d0e5fa82ed06851d667d48ad4868728ac2ed880b0bde1d641a181f507d2203c2a087b10bfe3d2c416882f172a3d347a986a5288a3fe480683dd17061bb45bd839306124a2c3a6480f8f2e28aa1a1c7590bde176c3cb8acb0a820f8c2ff882d105e3d343c98f531ff208047378f69170605341a18b7a90172944179854111322c223fbc30921651f3e9c086328f6317bc3cb8083168d1d663cb8a728e6b49942a08fc68e4703b41ff85a5186119f62ed8e6d290d19b67d48b7a80ab1bd402a449d9cd6179c0fa8fef249244e428b91410ba9102e2f38e5b041a0114205849d01523d6a330d017228e02a412d414ba02e3dcc8a381650b92032c12d84ef0786052c12e46359f121aa406191e907664a7c987461b87d6091c18494628a5b4aa496b833f0d5e1b920efc3e70e9a0e4c0ef825124f512667a988c2892f17942a3913888671fa481d443180b603bc101c7931ea6080a20dc7e7105a217c20d94830e424e6a217d27f260d10b63a38fbe8407000c1f185e32402080c8a2813d006235e21d7d3b52421017e9f0948680470b049b04003804612644058002804712640018735082619b2001c499085e17b40118003130e0ebc39a4003893210bc2f680030cc210b2001c0030932017c011873508261d0438684310c0220e43f8862512dd10c602f80230e6a104c3a0870d0006126438083d512de0e141fa91970d9e43aa217c003093217740f88433086232fa216c7230e690566206870d0e81008e2038023000612642ee81f1085a10cc2188159197e17b421792150c6a3e844d28103046a224c2a08497133215142238dd8885f126400185dd086610c40f88159197e17b4011852d085e242424b88f70b5a19f224bc499085a10bc345853b0c36125a0acc0230a5a056490a890482b3202c24c402382b2008c39ac52d1209008e1ad888f116a126400185dd07c6150491080230c0224944ae882f0f263d4c8ed92011ed21ccc394c0b3029a1fda31ac499000614d431a46958e1a18ca296c003093217743d884990bde000c2ee81f1086610c43e7852d10d220bc2ff8695130612640018f7d0a82249417b888e8e0f19441934695800612642ee85ef0d2905660ac84988d2f1964226466da312056230cc3d5030a17c461e45f5881a1c1c3a245c788c6133c2a285268007000c24c45778e924d9a2a9c5e90aa607d426793a50a16175407c80ff0ac20092273c66d27550cbe32c84c48007000c46d40d9819a0364012412d88d21642001c12d000605662d288b4801f1a9c4b240058826003a001c5db025a10b4218857709b220848a380b30006219c2e3880f03e630342738905103e4f2a001c12d104205942fa91470aee13640da85db03ea000c32e88750d2e260a001c315025a10b400280030c3234b46f181590eb21ebc38987211bce44b40008dc3124a091439c832f1b3d17d60968821228e02cc0b283150aee13640da842d000a000c30c86ed0e52303469681590eb21ebc2e38735124a091415c8d9e8b8f176c21684330862217c43385c7101e17d427348218dfa176c219843112ba202c7d486f5222221a460f89050bde1f3a394c049207d15de40591110aee17bc4824577a22206d42ed843308622684394895d120a15dc7d4481f8a6214dc447809f26ee47cc0c9818d0581202e2cd89b081f7268c06a85e92692057407d47ff86fa13f22bbc1f322290ed60b28d29228e0b040cd808d03cd0d0e3768342825b0ed4096857713611c8e8cc88928aef12642bb84990ffe24148cc85db085a10c48498fa1101602cc05481db01b2035c443872310f5202e7d0909303424634888820b0bb6202ca21820907da0e9c45a895d10230e3421f480b829a05a445a896f12ba0e3487b47ff893224142ed87ff1f5221a4409862c8fff444420985db085a10c484d8541116a257411b89a1284e1a948f343af875e017c3a443af885e0ebc849437388261c341b947418e921d02029c5db0716014a3d8c433086207cc2f78cbe8cdb03ac9d246618c5a20bc41c8f530fe251547f1892b05ce252a30dc601101620c21dac05f11c60ed445d85778bde1ec21dac12d00be238c1da85310a8214d429d887311ae234c081866d0dfd0ed61da88cf025a237c02f88e30c0220b441c87c90fe23e840758113118a107ca2086bb0dee0e1446543b58426206c8498415025a237c02f88e3085e186c2a08fc50c6e16142c68dea875f47bc2c2858d1dfd04b646d8577076a04b43ff881f0cc212642f683af110e14d421684310bf23fdc417881110f50ebe2f687ff085a10c41d7897d0a6e17e47fb882f122e20463f083ef22aa139a1d7c5ed086610bca4183af105a20bc40e8f5326f61c549cd46618932207ca2187ff0bda02cc2168433085e10c444789a10a6e139c408881d0b8e15cc0f98660903f017c4db81630ffe10b4219842f086217b465f8c17181a38e460847ff80be176c2ef89aa8333063c0cc82c0825b15dc1da87ff025a) (q (ReplayFast.packedGroup 6 0x4bec134436786ce1ba497c483b831a13ba118d2651e9a20b42f791068303188c8794051830208c424b80508463223c0c0823100a10ae6345922c8463127457a4051830208c402882b914551ec61fc87b085733f045ef82b924420b9c5b642b985724f8c57a42b985722aac2708af28573458c15c83b307f22cd442782e716110ae631488b90bbe2fba028c051030208c45ef8a2b05720f5c57a883b11621ec241dca2b05722bd41eb8f6710761ec644e841c8573221c45a8883262e2fba028c2fb030208c48b185e7036a0a6c46d8f4b03a60e0c37e88bb00a238949a382b9011e385c6d58c690c8a00b480487af0ed6021c236844f1bc6122c2438e090c1637f20c0c7b1082a060245dc6f517711ec690187b0910f221c45d888d242d1ec63d88577145522e602a8bb48f63060451583d7119e22c420e87e91ea61ec41eb88b1083a1fa43c988d71e9622e48ed89531671233e46782fa90770fdc41d48cf91b20604515823111be1d240748af511a60fdc46748df882608d446dc3ef26c523661f581f70462104c8498fa1031a1d248f780e90cf2082c1d18247101e059c26d47b1a8aa1ec458448d78bb60f5c2a0943d0c522cd2469c73b16f5233e1eb85410d764ee420e87ed0fde1d8440986d50e3a18b2466cf7d1123416c42047f781b23eba0c0c18105da1fda43fc53f25cd1f7e3ab87de8fef480c0c0466d8bb64ac42ff418190fe08c45ef88911456060405b8b9d177a1bd433682f316e119b6910828926aa2be20c0ca2b03021ec458b8b0905124884a2a8aab10ce3ebc3e280b3108106061f381b514563d2c45c8b3903020e6c2a085db0bde1e5c2ff882f1ea61fdc33641818a82176c2f787970bfe25245c1882f07fa257c3c98f53287206040be8f8d0005232e853918491232fd47d08a2b112203a428f88c98a823802448c3f1080a08c411a8f671456109c17988911f4203ac2ed854110a22db2448cacb15be2af4144808307f60f84a2a85c510be1f7417e82ff0f822b5215bc2ad056e0f32443c887017e02f455e488796d202ec57947658bde1d94932487f94562f7c43f82f3110e1ec45ce8bf322a22dc2443cb17166a4544584487f9456224443f82f30d6e22346fd487f84623e842028a2b046a147c7f6924b10fe0bcc4468887262e48845b4487f9ece495c2028421212606347d081f707d221fc0b18fbb249a510c1e68047085245bc9ab48c582ca07a245ccacb0f2e2aaa448c54125a5223635286a716d121fe0b180d7288505ae1fc816a846321fc09782311456223454a83d7112222e452883f9083a1fa47a9943f147e3d2c4648a62917322349828a94912328ac4468a9507ae29cc1fb8fe30fd2224452892b90b7650fc51f88c521fa298a448cfe30fd21e4c1fb888d152a104c4488a630512489c51f909b046e2a04353831c9123223454a8f4b117e28fa446c88d09c22942446d23514c61a6c53982d9262e28fa34dc5df07ee1a6a43fc12f046221fc45c8891111a2db48fe87e91ea623262a384cf0d8e14ac07583d70d4e4d142dd8f51167122f6376900e912308c41eb889123f922e6173887e911b3f0443f42d98bce0b6243fc8bd046221fc5cc8a2b16da1a9c45c8b3890ff22f44468a2b025e23245a3922110fe2b2a464c231111a04bc45f8af510ff104c26785470bca109443f850b046522f6097888d046222f47a58acb287e1fa48fe48c59fc61fa47a9854707ae4a1434e93450b764ae459c48bd8462223409788bd117f22747f148bd911a3d2c57a4003800630da378c0030de1096600182588ea7000c3a940078006001a3a5c0030e951f7e00187de907b000c41e461d800618723abc0030ead1d3e001874e91772bcc91a8abc911b08c420a812f111a0bea45cc3d701da4ab2446c88d110622d644c88b187f20fdc58b488d8bc628ac44693171fc64cd41fb87e9176a4bb492a838f0f261bb434e90d724022286059814d24a5220e441889987ae1074448c7e91ea645145f7488387ee0fd45658b8310fb0fbc205441787ae177c3528ffd24aa1aec1f9874284632a6443e823117bd09be87281aa846304bc448888311321d1c2a385e51fde492436286c311422ce4267826f0462443c222841684df495c0d6826f180a05dc5e748a1825e22443a385b523f522669a8881b080a17942a384cf0212226405992170d3a44ac0248f85041522668a784cf0bca3f4c498825f088e16d2449d1ab222e3f4a448c883111f2fbc98b8a2a911b4c5c5ca4883825e220c24b812e910728ac4418af2910f2bcc5158abd0d6e03949c4488391062aac7f787471f7e1aec56580ed0759220e40d80eb1fde1d1c35d83ad1f7e2b2a1d6c6a50a723fc436983ad07523d7a43ec87d17bd21fe2da914e90fb1274097487b9c761d4482f48779bce21ce3058dda825f04bc5fa431d9ea64d1480785c1063920ee1fa8b82904f041c981482387ee0a2490c920a825f2a640978bdf11a228aa410c3f725c504be0978bf48eb31bf4704412f8eb23f040974759825e2a642028a2b0eb23e84849909b01d60cd42d985411c1a18046fb88330efa0fc428f851d0ab2492c6f5846d208a36e4092842919b206c23acca2b10421d647bc8bb88eb3176c3ac854110f1208651588211456150451588230b4a180441787931ea620968ed92011ed21ca472c48238b4a) (ReplayFast.packedGroup 6 0x244578869b1591116e0488aed0a7a4edc300444b89a20b721c1c70d06e90b0e2ee8ae6843f11cc6fa40d78a6e1d92020c5f3008100a631f802901ae407425e8197832e16b410f40d780524e5c048898d1446035c417853b0c0109261fb9052844f17cc3fe41d7943a27843128a18808350ac95d40298c7e00a42d68041099e407461386fd1c4a239c1138e270a8215f42c08e010baa37d427d81d71bce3754124847508e631b41408e1484933fec5d042278dfa3894a0d81d78b320dec46e40418c7e00a42d685990be650ac1c140298e0e024402080290b2215842ca863f0896157c0eb87090d590106383901d0dfa00a431f809108c6119c1618e0d1c4a010422582270d5e0922225c17103d209f40f34227899e235c1138501119101067128e0d100e010431182498d221d6a020c0db199e1ab4124850d1a0e146c08c84d118da04c414080410cbd0b0e80e8fa10a4a03a20ebc0db100e49f2067c5c90d5a036c067927d2666075a113ce1b199e089c68382e726b5089e08d81191c0231b428d82811c421b2470a40cf819e089a124c6ad01b61474292850d03af13442258130819f0eec1e28249058500a60488707203a176c31f8565033a06440cb8e0d0dfa38940148df511c608440678ccf08b6075a471ce0d01b6333c47181d782ea168c5df8dd503ae31b408c811f27762cc2014c58d0051238e2a284470132130246bc1f925c9201e021804d03cd1db62678527221e0c9a383d01d11c6118c31f80910aca201c94b85610ed9087e94b855f0ba2173c2e480e91f42104c10f88d701321c1a403c4630aca06443b6ce0d1bea116e23681b5014631b402c845b100e1db404390c9004e05c469c4683833a1a0a471c5f32856156480e8e0080c7159422c845b0cd6018c47b44d389a6033c012463f8be6240a048c091081a1c342f9874088bb131c260865108a90cbe1478912848b0fe482940d79ea6287481692dc8123091422e85ad0c7e059419792970b92035c04883a303d51c1e2318b2f259a1c1c263432f865e09148888f4b0bb605d44f78a19145214d44af463f848a444419784bd91c627ba22ec5f3048a3d2ca15832f272e0e0e3a4863e848b23d42f9890711e216e4236908307060cbc47085db0aca1d244f78d7508ba37d4031845b10023ec44848705048a0b7419384d51e721d0c297853107e603ac25e4245862a0a6c31e82511b5e0914499802d1bce12dc6364909862a17cc3a481f505361d0439f859707e61b0c36285c90b9e157c618813101d609448b98daf19be24cc6f34383865e23d42f9890711c2176c2b283830e9227bc2e485cb1ff635d4706845d199e16e4841846d0b2e37d4382806308b620047d8890901d64e0c8bf4909862a0a6c2978529064e12ec1288e15203636ba483c8f52125241694889c692030e3c9bc48f591e2161419788e102ea24042ed85f311ea1d02481c74908b9240647885850be6043247fc8e10be623a23fec5590ff923d61f9917d13dd23c62f9832f11c223a63a48e0c8ffb50ac6fb44bd8bde478a22ecffb11ea105e25e88e8865f11742f987491ff6105c88892030bb6198c19793870e424ee2258c2850cba1312197c32f0dfa11742f98749082e3d2c2a084b104fe38943adc71d1c2912c60da8ea11d76156423180a31d3231ec02c896d1d2212cc38e8eb0865f11742f98749082e3d2c2a083ef02ca23c41bd84b1065e05946ab837b048e26743ad8da30dca193c32c8f171daa12243fe432f86f617cc2cc85590a360cba258c73f09621d0a478c41702ca11742f987491e9615041f788f111fe0e8c75048ff8be616642ac851b07460cba478c5f30e921cfc3a183c307464e02331cb2d0a8217bc2ff882d1e9a141e9328b88882f11749c585f30e923d2c2d28417152512c61e1938088bb17cc22e87491e961504258432f933a1d6c05186e50c9e0cba258c5f30c7d1176258845c897b141c47844b18be61d2470685410b7211b43a485651c02420c25d84b1097a37d470a8de718da198c22c88070eda1c64a2588f7800216146ba445d91ba117247acffb26bd117622e88f38dfa17cc47388b98e92389222ec45d1e9617cc3a485410c7f383445c8e0088bb0c542f9829b0e9215047068e010b72420c25e84bb0962091c6fa8c6d1c2a379c6d7866308ba00b431f8eaa91e30e3c1c58a7691d73ea45d9433187de0cc2474c507150a0e345cf48e78dea2eaa472c5a51395238e50e9493141d035e1f781651a52035a470c5a513991ab635786ad0261134e26980248eff1dfc30048d9a2ea250ca3f8ebe91af082c2b08d830b21134e48f84d28163172c05848d390d61fc481d48cf87a22f12458c8390fe2414a108c19b1161035e10880cb8196035a254c06d095122e62d68558916b11a42ca48b183220092447c5ad004a0cdc8b2475b87de4a5230ec75b0c39050693280ed18a1006e00d81411c6d221e19a8bf4846735ec119488395c244aa427c68b22bd1eee00a846a84c309843ab87ba90330cd4a3a42a78f860f441fb8289054e4cfa06bc0d700491f1e2ec8bee8f171e2c00346e987a615042ec80bf0d52213c90885c309d620643f887c70dd1213e1e9882f10721f0c3f886e985560ecc97142ab817e1aa415546e78dce051c2b1433183ee0e5412383090e9a136c1988293052205840124269a4ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17642f785ff105e3d4c47f890c89970f4c9784251899614dc2e184dd0052094458344cb84a213740148535284e20bc7a993d684a317bc2ec84cb0a6e17fc41987610efa20bc3f084dd0be6094404884dd0052132c96d85ef0bb214dc2ff882d1e9a3fe45ab44cb8a6a13742f7866d1261094605f86a909d6048c36984cb04a1247e2049032842f05d410b44dd89ba243e29a88d489bb24d459685d90bde137429a88d5126a24e42f7882d0f233d3448741c787aa071c48f8bff0f22070490941c79e7e0f5448f81c717fd24ee9628ab092734b6c048493785d6024249ac2f1012124ce29a8ff6924b05d4a10409181222a4c49280910b4a28a40148b67075b15049bf9454812314d404883ad0b8702fc2ec85c2875b02444928932812302444928029168902460488925126a454449a80290d6e0eb43b2c5a514c10eb63b28405103603ac27786a5075a381435d92d48ecb17643b28b06926b24c4499d12d10d2204c4708600926300a44fe492f817e4f0a496c54d217124ae6e387191bf1249617c8090844f17cc11349238bde0eba484c909017a02fc5574909a3662752355c5a50b462a42048c9090d56024448b89230bb616941c783d706b217bc59940919212466404882fa92471aac549436383720d8a382c57f0e0918661fe861880470034011491f8bba255a355c4d90d5523161d088c48a8710042a140898bce022248ec02900a1128e251910089cb128c272491b87a65192393c3870e4d227e44f924a922f0fdc1fc8b129193176c464490997b21aae29a86aa91ff1a949a246ab8d56242448b891b07f223fa48dc5ef27b217fc41c87f1105e3d4c53783d70cda1cc452a86ed278e0dec1eb94932602299c90e8a68922f176c35589090bde13442ff49098d56242448b88d51489245e3558909149e0fdc47f490387ee240a48ac7f110412446352804e8d5717cc0ac89110d55244e8968b529223176c2f785ff105a3d34545890f9ff22f0a355c90916590d1e1a3869d2435170e336912d0d56170c730490d951219b452d4909a332238a483c0c313f1240e355804e91ff0f5c47bc5a5071e505a47aca5523d228ca478c3d3260123a61e9886082d30fb40b4820891c700a417d40b19eb60f1405890da91bb0f7483448c987ae0d622c7c6750b1d22d67538f1e8ffb0f8ca2247ab880251b2014c2f30051089e2dc82268eb7423c72a4707994236540db8d568e0b15f41ba932888c319bc23046c9864650c2356c06f1f951a6e37a8b208cd71c3419c4663833a1642320c1bd1b1d18fe2af876c8c4b19749fd45978e3200022c8c6f70e1a50d2296c6310f11141e27781a10415087e1e6821f26ae164a233c4672349065e2e881968a03010c81f41b18362312462c81c718c113ee30f8bec89a7174410f445ba22e400a1e1d04b00de22d211ed35b001605ba10fd3290799065e2af932921da04c2031c495091231fa020c21f1c2900a61bf823d143a407411e80290082018c2a08601105a3d342838b2c80c713ec0144041a70a15144644029a03a00a4020846d08c637d40cb80631c19065e80e80410bb608f49c581970cc5094635d934c847b40747df809083b70fac7c041d791ae042a067c5c9245102462f981d7047a166404880cf131a076c12880eb270627ba128c1d7099e407461384d9047a033c014829b1a0e0f0c2be85810e0a175437f8bd7064e140431e8251199e16446d743c3a03a08f40678091131a075c2f9802903b6116c2d680010e821cfc1e186c509a614b22c8c0a70f55134e6948251049e0c9c269855f08d2066c2cb452d87d651746c083a312c2385222dc5990be616e44f793a501d64e0a0ebc23d0b320244067802908b616b4a1586010e7a20e43f881d688b700a411e85f3203a010423690831bea018e03188011f620c5414d82471b5e08fc83e86411bce12d470a423d88b608f406780290122444439e901d1c1a11649cb89e1143227bc9d285ef01d6086c7a687e70c49116e06788fe88b30fd41fb8a0288ab41cc7ff423d847a40740678041012227845148197110a27ba11ec0cf11c238340148565044e11b423184551bd61cdc70386670479115600080cf11c2089c23680290aca118c6f5866b047b11644008fb1062a0a6c1238da5126608fc11e8ddb0c7a009c22a444b8e6e112a067c0cf06ff17cc90140cf819e202c22d83d506fe51ec58a437f88b6033c01487ef1026202c58a83f7048e18b49c883a306fd116e7e0845b09f717cc0edcfa1021213ec06d81db212513ee7d090930212076c20987490e8203a43848705064e147c3569330897b19d42ca445b819e0f548c6845b105e20e43c987f125364c04a3d8b7e88b7463406783d508b610741fa83f71701116e7d080eb019e44443f487931e7e4a6c3f6877d0a82180409281c51525033e04884fb097a116c41c87f1005217cc20f837b1f42104c06781090a5a424c0ed80db0b22111c2e385450d8a143435687050e8116462dc88e88a5b042408783eb1a5209b4012824f01b614b2067c4bd0122033c9db44fb88b620e43f8882d1e9a00a42f99203083e0e3c1c284fb0e7a28cc9328a2e89f72a8c9328ac289a34a4c41c445b8bb6024426884bd08b6150430080cf88c615149d284cf00520244a0985a5147a34a49cf820b0abe033a268c5410bfe17bc55444bd85ce) (ReplayFast.packedGroup 6 0x26f44df91e9001e26ec1c5840b07da270a02fc3d7228a21ac3f888690ec64a6c91a8a311486107c205838b07da295a015c3d7228a21ac3f88fe3005601f4057805f022629a2057c11314b101f691a81a080bf0f5c8a288690ec61a942ef82d924aa0fd44e2929b146d00ae0898a48804352145474005821e017c2f98091000a04bc010802b0bb617ec41c87f11e762f62015ca170a8223545e040218756101c048800500be00840fb802b1f42424c84d86a1035e00447bf9443057a23ba015c5f301220014097810f0bda00ac4ef82f301062ae2015c10f00be0eac00285f3012204bc01583870bb617ec4178f531ed21bb472c86430d3a1e4c900814f029a476c01880b302f620c43af878f105a1f542ce85ed039e494c9d487030dde4df48c180b500fa1a7c1af866512321f7a015c5db0bf620bc7a987930b3a17b456d8a172306476c9008e591ed21ca45aa40218be60244002812f00be043c19885db0b3a509459940058756017c0878091005600145f780210826034c8498fa10202426c35081af1ca6021640c82988043176c01040058056017c08780910be60bdc2ed85a50b660afc2fd882f1ea602140bd8d69035a1a840d78fa10202001407b814504bd0216a2a8b548057045c02f810f0122054c0ef80af070e05ec2ed85fb10721fc4418875f0f1e20bc7a9882d103a1f542ce85ed039a073c0158727055a1c0c57289790af24df41af8e590dde1bcc04240af821e017c2ed81530122077c2f6846d178100862ce85ed015e0f5c1ac802083bf17cc5e58af317b60f8c79d81df070e0fd43f584131f0e23dc3af87410e021b3c9be415386b6176c048810f00be0afc2fd88310ebe1e3c4178f530f2620b440e87d50b3a17b408b81c70662509447d8aa707c648043988e590e060e1c0a986ef0de60d7c2bc937d039e02163378065090202143b4869f10790cc62ed8b2509aa2dfc17482dd16a90afe5e585a5284a19b2148c7031335097e20981f707d2510c1e68299108e0a420e3c17b02f22c92057c1c71655017e15f80af00be0eac2ed809102d2170a057c05f057e0eac2ed8091015e05a402885fb105e3d4c087833111c905a684985d31f42067c160816901ed02be15f805f03ea3e841f483ab06120e4c2a180af04be4c4c0b443ab812217cc2d9810f0b4a176c37e8e09117617ec4178f5311d50afe15f810f01221a8c59a8b2b0bb60eaa351c5ef0d46176c3e348f187a648f23e3d38f07f22f62351cbdb0f8e11b215fc10f1666043c02f86a3072623c448688ff0d6e20b47a691f507fe167404885f3121e16cc0fa840d07da0c2481586c7057e4f4c4c4490f85ba2d0a47fc07505d21bb447f490d8bb617ea47fc82d105e3d347a991f507520ffc9ec873091e302442f9805105ee16942d9888d0d6e381244fd3eb261206aa351c5db0122043c478889f166617ec4168f4d021e17cc90186a2913f23c42ed85fb105e3d4c44f938f09aa0ea439987f310c60ba45bb48f1966a19f45da489f8fe62c7a333caf102aa2eca0efcbdb034a2cd202fc10f0122176c02f8bef0bf620b441788391e9a3d4c3f881df15ca4ff455381f70cce51547f18ab91ef62b1a0efc5db0122043c02f8bef0bf617b444f882f1ea6077c23688e5a8aa2d6a0efc309048e0fac0ef489f8bb60244087805f17de17ec41787931cde0eac5d446a3a7fa13545c3446d8b4a11b202fc5db021e024402f85fb105e1a8c4d98af08d47176c048810f00be17ec4178f530f26199c7378e5905e6218a02fc05115e619b42f7920f176a0f941c9830900bd1a061fe87031fd519b61ad8b348ccf1fcc56845fb8bda4a3a2e1c3ab00a115761e981a98a6a50f2087c90f021d034e1f780d3035111b691585fc87570e3ca4a42ad87ea0eac980422787ae170a087c8e50cda0ab429b81170bb202442f9889f0bda16742fd882d103a3e847e086b7021e424c11385b302ea11b46fb8e050a3e14749258e071bd61c0434086930cce15d46dc855d04563ae440086a31079227e08b889e91cb0bcc15685370cda17cc3a492ce8fc30e4c614466d855a19b408b889f0fc22cb244fc09100a119b608b809100a20bcc3f085370bda19b4583481985c20a4226dc17b02f227aa156c2ad09b518ce2f9881889b702442f986b7066a16cc3528e048353424c7d081af03520822156c2f305ea2872149c2ad09b50a4697d924a83bf3d4c3c9910c80eb10341f5830903ea0f3414890ed07260a4c0ef8f9b0c6601d47f247e18bda17649c783a928891dce1c68a0a84bf097c849474f9ea6239c7b446798cf2203a14ac295123d170e2f683f7004113ae3a7877289ab0ffc9c743638bb643f2048c09b06fe02421acc3f507f22c920e3c5db284a2f020d2c3d50bba17bc1fc81c70bfa0d641b1917c813709440d280910be624d401489cb14be020c2f7809b149906960488fc1126a00a412881a5160a27b4224c5a50759069649a84490a8217bc49a802904a2509c4168f4d12720692224c2510122176c472942525b6285a0d2c08303490b7644a9486834b2c147fc8b54834323c44e2411387ea18a204dd209218a1b1c089889f262206840d2858d0b0a156426a84d7004a0b74224809b0d1e131226ec3d307a227d2128c0911f8213741288a4e89bb094426e85350bde19b40148a6089bb094449a8535126e)) (q (ReplayFast.packedGroup 6 0x282c20289f5051207dc7b38fa121262824075818d07f6515442f87c905a21aec9258fed26ae03a486e424b8296009c058824b049e48547d0805101d609b42a09471169d09b62f68ab104b3166c2a086b4849f2d2c56785dd0a824af4428424b8826052c01380b103ee3d9c7d09093031a092c1f480e90dfa0f3418993570302492c1f8851f10c638641d285410265092e5a591510df62ea2115c6eb0625076e05e80bb1699052e0138a0f02960bcc351414b804e283c01381db0296009c2248b4e83b7009c05881db1386282c1f883aa83b7009c53f802707560fc401380b108922d2a0a5c9c314ae488451a4027882647c401340e99f42104c92682e10842492a013c0270be6444411583eb01d20e847b38fa102962024136824f25520a4c19f86e524ae195492581db0a4617aa074c22b0162009c888805102960b0c2f99411105a1f241f5841303ee1d243a080e90d8a203c1e4824b23160e5c13693808497104c0fb83eb0e8203a4362880f050e1aec5e183fb25be3e82115c02705f60f941d08f671f42499c404826d0496025c3e0912103bf0a140c9c30d25fe1be209bcf6706b1009e8cc843105e6009a042c17b0e0615d2013c43103ee3e8484980eb0212064c09b822b004e26ec4df89c528aa077c0f8828907f6217c43288670f921f743af87c505160b2c1828303069a21bc4208357006602e412c86890de61c92013c193131a07dc7d09093021204dc209909b07ca17cc4f08027025e06bc04285fb0e1e4f82013c3e303e23e8407584130a0e23844fe802705122864a2a86a707f60e1c42f886b242e1f8c3e480b9060a0c0c14582cb04b20d5c379913a845710c40c9822b0d9d0dce2a09470845707dc2188fa12126042409b84130326426c1f285f30bb608ac09781af010a16742fd870f27c20dca09bc3e506120e4c2a1813726160b8492685f525dd0dce7d081090826426c84985f3010a1c9c1c392a4845700147d080eb04560dcc2a092210eca2d5c3bf838700fe2d841cf85451b8d0dce1158fa101d615042d283ad0e4e0e1c1cf877f00fe371c2a28ab683273e84084841321360f9404d933704d6064c1c983728d9f1ca43b292210d9d1ca6394922114c11ca61d68a308e4f0eb455945eb8bd60c2a218c2fb005217cc21843898a7650ea12ec9131781064e20283e5103613bc84d810904d6510c0238c290f09026e928809a820751544e940b1a3320e22011c10323e24ddc1dd818d03260b0401180b104b91bbe538859d17311b3e2d28a3c86e7104c84d9093035e3dfc7d083ed271a021432d40f3817203ca166c59b15e908ae1ca837281e70b34168822b01e50e261c48a05082a1a8e2f987490a824b3a33cc91d13e90e2619483888cdb166ca414665931a00647f983d313a518ce2cd805086b31d043a492fb06b10ca648e83f70bb617b41eb832888631d243194389882a0bea194c59b1fe50b8e67882e3228d05ce35d85c6810b07dc0b9808507990c5e1ec83ff062d0a7e17f83d90fd20a7c3e883288543178c9a58f870542435a14fc7e70fd21f747a9829e80c30be4030431d87ba4cea030c06117c10c661fc8fe30fce1fa47a6821b0862086216cc3f90317178c87e406180c22eea07dc54922360b6409c406185ea0c640c582ef0712018418e80fb14ea1994532431d863a2d243e58abe863b0e2418e866587ee3f8c99c87e8863b2e147b38a748317062c5b7431985ea0bbc1c58318862f0a24353831686330ccc1e884190fd22e6c5b786a705120c7218bc319062e0a74721440b8bd2102a18cd13706324bd41544643863a1fa22dfc0630b7d186600680090365018617c806080c7186403180b48c33120c24784911905174e6978d25037e31222e1cc99276611f464545bf9902325a228c04d08a115e66fd8e0f090a377a2a9c2f50d6d13ae09f9030854f06d415340f380ba13ac07941cd8ace15bc0e643c5878a0f241ce836e8a9b07a40f2809f0b61145e0c784b88a1f02740f244b9813a3daa153c5a1110d07fe3c982a703fd12761d181e486bf04141af446d871e22b2062c76f0189102e06a84cf0a92154c287435f8d8e16fa0b0c3d302c10d660fb8fa1082647bc074924d0cf10cc62eb805485b303fc01242bf8166459a030c2f516d61adc03042bd81d64b2c0f342ad82be059c01242998b5a24b212fc3850c3108b6116822f0fb9077e1f183e1146106861ee83e3146906261278024806b00d42d485c90b961a1c30a416182c244c20b4c0e70271058661c88e882a70fe48ac414f897214aa0a2c3ed23d60584160820e8227177c99540fd8f16062207bc0fd0d8e153491140d38a9616a496640b59d9a3c242458c98815f4f748e68c7c8043008454d407d8dfa385a010c02105e61adc03e8747243e297a03ec02105e61adc3a3924e80571d1c9248fef03ea179c24e93db2272145c8b84021951600ac54b802110d61fc47f1920314e900ae0158a9280bf04f4001402b951600ac02f84e100fa0bbc2ef83d7228a18a443483f70ec623d452a8a4502d2003c1c58a6680fb0bac1eb914510d61fc47f193711489017e545802b07ae451443587f11fc6234c02f930114d1017e0808a4907ea4b8c1738a4280572a4c1eb914510d221ac3b187f11fc61384015805f05ce29144e0929b10fa28ca02fc3d7228a21a43b185df00be) (ReplayFast.packedGroup 6 0x32645289e4811b000c04984d904a206948a38f730b96009c1d0808d253a17cc9888847261205940fa83e5080e1cf48da88450e6e000492d8327049a4bfc14280a328561564495409380060be4049408d9a5205948a380c901a20b04108808d03c9024e1458093026206620a0c05f043104c62ed89291451024e001828b0126009c0cc8131036a066401385db052605042ed840707fe24a49cb824b22950a4e2ed892913c105061ff93ff1116077a098c0290be63dcc67885cb228e4a749888029228e211c678930901661adc0b281f507420f942f984070e7a211436286c324b604c497f824d050a21d403d80a30a0205042ac8a21275215e2049c28b0126000c0cc809107fe17bc14986ab274a171c07586bb04361e8c3e6905905ee1d92149c0912266176c2f785fd22fa20bc0ba8f530d2a0bdc149945514c10a4ea128add1cb209de3538b568127000c0cc802707fe176c04980290122176c203913d07fe17bc12586ab27fe45f42fe8175105e1a547a994550525024e04884cf080e44f42f981f50bd21ae42ea82970abe11a404986ab22fa30c40ba80eb23221cdc8b5424b899e00a49d28545049603ac34385991861024e23485c70a8a024c36286c3064e1a3c13b4293937e50944fb428b8006009c1458292861b2134a2a428b85f20a2a181c33b03d90a2e5998cf100520a2c18189ef160e48849db430399e20a2c2cc840700520c0a145c02905162c1a181c4cf0a8a092c343914a849715142e485d104950a4e0018199004e0a4c181830585ea2c1a181c0912722515442f88690f92204c300853b16624e942e380eb0d76416416783fb04aa19ac59342e1a7220eb215bc28911225152149c029160e4e44145c3ad13dd093e0028a9483bf0f8c2f78c3122fa17f47db805e834b481448e415b8bd203d406a845a827b02a401240c78bba2aa2058d3931b01000e0cc81df004e093c145800317be0ffc2f78117008e0f5c20e87e70fd21fbc7a687930f86204c10d8f3d242203bc07882cd0bba069447e93df027a00c40ad87810f061d2c3b8822910de031a02dc5dd07fe17bc8be8c310bfa016c077882f1ea60ada001c1990516009c0ef824f00060ffc2f78117008e166405883d52902107429d87e71e9a086c79e80eb02ea24b44c9817d85b20c62058c3ff0162244457840b18bde4edc1ff93a50b8e03ac35d821b0f463d343e687e72881000e2f7800315ce02c43fe8bd8816315242cc938b270a34a4231809f274a130407f80f90161000e2f9874903320ffc2f782930bba45f461885fd00b603ac077882f05c2016c2f78091036a000c0be873d1785000e2ee85fd105e1e4c4bf800285c3045c2a493a505c214ec70042e19ea625cc15bcf7d04050a4e2f9874907fe17bc2ed917d186217f40ba80eb105a20cc7a6876102b22b64a338a3905322b8c29d832515ca1a949b9428b804e06640ef824f165a2aa42ee82f507ee43f4583424f85ea0a2c2f9824f0e920a4c67886b7111a386a149ca9905ba2db2145c24f167109b6410825991121fa2127c24f1a5205948a380d101920b04108808d0939093e00e80908497133c9d284630baa4bac31f41df91c601420ccc07516f1052e4a3809f029a24940f6412f82ca451c0cc850e8163111c012407581620be4013807501622c54097891d0bb650444168f4d246220bc1d083e503be052c56441dfa1660c245c0414b970205940fa83a107ca100418482b7185104be0138b150bde2d140418a048163009c03a8b150bde176c5c483f907ae106c7a68f3d043604bc2cd80b107ae06d456489411732017c39e87930e162e02058c59b0b322e641da873d123a28145a2923501622e4a097c3d70bde0fe420d8f4d1e7a086c2ed81f300ea06d42fe88c9105e0dec1c287931ea6265c02f939b0dda2b241f6816522322e0202fc05b00be0802058c5ef0b462e245c08b8f070a139a03acb79004e02c45388075000a2c5489982f70b4a17bc2ed85fd105e50941f2814b06120e4c85982dd155d01d603a82f307ca04bc2f7824f0b4a176ca439425105e052c18483932166092c4ea407583be00a448e86ef0bda176c2fe882d105e3d347a98b1524622e0453885db271e0ea439886ed00e9077e09785ef03be093e4e0808314a9077e09782dd1689052e16e8b40825f29144f3844915f502c60138b8914e200e458a40478bb64e52013d199004e02c4097804716ea0bcc0588027025e011c5ba921516f6280459f814b158217748c28793105e50420a5c0b1004e04bc0238b7507d2101441d8b3f242a2dec0fb8f67212603a45b983cd0e064d6418986a703023862023c25917120bcc0238fa101d6093c4f993171685011e202921500a20e841f281f71ece3e840749267079a052c0b2914705c6011c83d81de84b32e2490a805105e63e840758cf102962d14127c3731409052e2f689d504b22aba097c0b1004e04bc1ad8b88825f009c5bc8431004e29c400283e50be6093c09783f10296176c2fd882f0f263d4c4128ac8829717cc097814b13e6263444a9410829717cc097859d0bda052c125424f805249442d28a050a8218044178793049646145a2424b875a2aba0a5d1831689009e8cc80270162092c0a582f31415052e125814b004e02c446f891d05e617b456785dd0a8217fc3a7882e8497052c01380b10496))) (q (q (ReplayFast.packedGroup 6 0xa645968b5d0bde4e8c9d2838917a90a6608b8b2d12fe2b9c02d8b8884b30064011835f165a06a65738b5d12462f62079c3f9116100660798259035200644428b6680330064079825903520fe496286350fce520447e8f4d0a76053479e8be502ea027c0f5829917de48c41ce8bc88353176c19f83d1069a06a455c434d82ae17bc9088af0867f01d4568855d1561096607985ef022e0cfc12c892106be0c645a2433f9576096607982592589055e1fc92f281e703cc0118157064907fe57e8b1f0c6a2a820abcb0702a318d459940f3822e008c1a683d106be152455481f121621aec5838b1510420a241fb87e70fd223f43e481ff02ae0544079429795fa2c7c6618aa080330064161859900462cb42f785fd105e3d4ca2a8b5c8033166400c82970bb60cfa14bc01900461664192829723fe180459c853b0b5a2cc2192c023155100662cc835907f217bc00c832486b3008c1a6c07516410cfe1e89064864b01d4569418582e207e486a40fd8d4a2d6a011c0fd22223d9c37d85db004601442f68185064a454c4348813067e14dc31985f8867f27f43198932864b069c5e4425ba69248240c6882704b5008e01180fd80ea46647e0802701fa0c9419f921515ce2d7498a9184867f46647e082fd004d03f67e08027233206d419f80fd069a1cec55d434d804e0d341abc5dd071642d21a6c0271592208412bd48b0fd103f67d080eb0aca009c109898d13fa27844458a0507160fdc410828921ae23f43f380c1017205443e482d105961aec92586f70e0228643ec825701f90cfe7e0919900a217b401382970cd90c965078a1d242a0bf63f98050852f0e2c9f64291873a45a20d3c59b034d09762a0856c834f0e0414840e78c3250047e880e6834b0f840d341859f82009a097c79d254501d618a8327000617b42b2802700ea04bc9e785db0bfa20e43f881851fc62cb20c2c2f9062a0c9c013824b000617b414b812f15520594a218cf1253a3dcc2ed8565279e17f44198761105e3d4c2f98b3327ae14dc35b86a51c0a37ec36985b1094a1aec5ee412f862a0c9c00185db0b36069417e8315064e01d41ff8297000617b412585fd22fa20bc41c81851ea61fc41928165134604bc12e882116ad0c9655d882115cd069618a8327000615942ed8633062a092c193807500060bf40d2839706120a5c9ff89e1143a433c376949085fb0be418a85db064e000c17e85650c650bf618a824b07420c9c03a83ff052e000c2b285f327fe45f44f0817502ca231419f80a30b6106962f682fd034a28644768bc285fb06945ab4297862a0c9c0018565004e0a5c9e785ed05f90a5e18a83270006166c14b8315064e01d414483ff069a17740018565049617cc8ff917d105a20bc41c8175030a1f243c987f127e620840a6835917860e5c20693c104aa1d249128742852f0c54193807500060a5c1ff8356852f07f418a8327000615941928297105e1e4c03a83ff0bba45f40ba834d049617cc4b18359874215321abc565064a17b400c8b5c869b0c5419380030bda1594013834d279e0d5c8c189ee86af0c541938027160d0d362ee8315064e000c2b2807504960ffc1a68309072e0d5c1ac863323fe45f4417883902ea1e4c3f893f31042053450e83e50f9d0d6646592a286af17742b2832527fe27f21a6c3ff0bba15941a6863322fa061450c41df8b36077a1a6c5dd0b364ffa02fc85f10d23d343b182191e9a07cc10d822d00bd0cfe0f781e50b324f12193c2ed06fd04be1cb812e864b166c5b643138c6a27b217ec5db0bfa3ed408741df8bde17f441781f307c6265c0ef42c196ba202c55d4297a3fe2aea14ac92f275a2c12149c30904ce0ab4145c1fb052909b60ec909284a300046b3856f1bd109362f6835f00a1092e18a80471f7e17cc18a804705da1d220ebd3a5099e075a057d3dd015e47344a88c12844f11ec77c414b8bb61d7480641039b2a3a840dc8d56808f066400180470206009c17c814b105a3d3452792a31399069691881851e9a20b475194110b7a17dc340414b8bda159419a948282630f943d541038006011c0cc80270205043ea2a8b068207024c2ed85fb105e3d4ca2a80d185e62c1a064cf4b160d02363188834808f000c0cc8027011a03245458a4f0b36011a064c0d10192024c063822681a3032416184d5165903267a58004811b000c0cc8027011a024c04683ff0bda1594064836314c103262f98a5b0bb651544348813087217f2049c5db09a902360468a4b04da290a046c5db0bf620bc41c8f530fe23f8ca2a8b008007000c04682f712390236013808d167217bc04984d901921adc0288535242220bc7a9947d0d4a18ec6fd8abd026a451a064c4d90bde043ca3e8a628127009c0cc8003011a2ce404983a107ca03245b485db056e040c059914715e50326028811701920e841ff85ef01a2249c55e805b0b32052c2d18b6281a303242ed83a107ca040c57a4093804e000c04680931671032689980508127093c0498b6d01a20322081c3df05120ffc0f98f7d10be219c43487dd0f8a1d8c17e886f15d60802068c5f3110d03262ee85ef112a17f2049c05122662bd2046c1990126176406480d70bde000c04682f900520344417921081a313649d48f531cb2040a064c00301260664013808d05f200a40689317019103464e89151153d) (ReplayFast.packedGroup 6 0x2049d2db0b0d016e176805a810701d400c8a5714fa291c44d89c280b7020c0da8005008e024c89980ef004e066402d8aa105ba0bdc558405b822e1694590895900b503be049835b01de020c0028093226619f455440ef9ef2020a049c0830126009c07780930106009c00283f11ef22782049c0f10332020c0da80470bb6024c3918b20812727a404982dd0cf103c604180ef22a621a4409948713dd03be2a0887922a500a601482fc81070bcc04140c587fe1fcc0ef409b86124472041c0c5004e006403a85f30106026c2d986fd066a1bd47044083818a00640418a3314aa48841ad89c0810703141ad801914c20314013801900ea06842ed86a728aa0a2442f89cd24e2150404181a50b8a17b435d8e67147e18dc3868a36818b006402f82c101de031452a81a9138103be160801914860b844de40c580320b043cb89cc80bf0064062805f14e1031600c8a4e80bf00642ed80750bde0ffc0d080c5146a295c02f8f7c818b006403a81a114c20ffc2f781f30bb60a243cb94450d4e515415b831d10be219c434879f0fba08b43e2876304360c0415480ef01e208ec18d874b281e0312160d1330121024e04989e881e703cc1bc42a18cee0dd214ccab516b50a5e9fb845e85270a24733425d8702374212cc1d525fd095e5458bab02aa2b9a127c619100d092e1af8090834f524c517409183fe0014048824f0bde095c0d3824b06862a0212bc1ff049600143f98a7e849f07fc8cc80050496291c04887f314a109360238027148d077e2ee81de84571cdc2c9421784ae414a0ffc2f5003107e61eb910a83d70e5c14940858b4202120d3c091049d026e1f4809a80c7166403140358a9600d20a5c19916f905260da824a808f0c540234003862a000a09dc149045500160da800481f711d422040f387920d9a00dc1f90035031e1e8813a80474ebc70c40198032008c58380f313fa17bc03a8b4f0a82176c73685fe803301d40638023003203cc0d48b210bb60f642a081a70d4e3d5c18680fb0d761a2c8a88b310b8e2cca063c0f3004627bc0f98075141e006406386fd205a1a9c1d282ed140a0adc18b80b31d663ebc35b40c780ea008c07980c7029606a62f78082829701d4011801901e6031c4f0898d141e17bc1d78a29205a3ea43f986a707124aac42f80510296288c0a68f4d0b324e941d280a3042e07aa063c9ef018e2c8455482972309069e02893cf0bda09720abd3491f5e033444741538c320792082c30303dd03ee1768b1481e70be400c409f827e06ca00cc01900ea23ca00cc01901e6524c14c401981e6006401180750be62c1457e85d9013e1fcc37a80510ffe056457f409f81e600640118b050bb201d457e80fb1612041437a90e716061ffc0a6809f0b5a3e4457f4105804603cc03a8afd22a621943af86f50716168c345872a81f703cc0118019160a176403a8afd0be6166c0d391bd01f62bfa079c075020a055c07984cb02a6283a0adc19d1ed5055e0829341020a008c481810f85de2c52082c075004600645999493176503ee380840d0e81006607d8b5d0046006407d8a1d112a2cb42f785db28a103ee07d8023020a2c1c2f783f907ae176c3fc410581f600644fe40fb81e617bc1fc80fb258a1f9c7a6821b01d61fbc409801900ea520c9dc93990b3614f402893a51f9d03ee079801900ea055c08280fb272e17bc507838b09cd041631980fb8bde520a079c0230be61d247df810f10d6245458a4019803203568f283bf134605749a480d50a92446c07d833702b500660ff80f3004600645968075143a239c95082c0803307fc0798019035217bc08285dd01d601d446e88e717121cc41ff926e835303cc0d441ff95ce03ce12680f303fe17bc00c80eb07f2086c7a687e71016096403a905313e909360ff85ef003203ac9e641ff80460964079801901d601d412681ff160a2bf44f280bd07b614dc7a141ff81e60964126802300ea07fc1ab8312849b008c1268b06852f1e6c98c424d804609640798075049a27ba12cc01904b217bc07583f904363d343f38105052e414c14cc075169d0a5e1fc882120a6066212cc0f300460a5c583802306b209641c587e911d22c5212cc3d503e21e4c40a8f3f162a0fdc12c93b8852f041400c40f3803203ac03a82970bde0fe410d8f4d0fce03ca14bc02300ea014c55040f3a0a624ea00cc0f316ba0a5c0798019053217bc1a78a1c853303cc0d4429795ce03ce011801900ea0a842ee83d501e6202c14c829527be1e4c3f4882f28f60a5c5828afd15f614dc46783250bfd0a5e2ee880b004601d485a838b052d0c9657f85ed25b6014214cc2a101e6202c0118075160e093640585dd0f3242d47a383f507162c6c0cc834f25b60932079c325053217bc00c8075067e27ec4fa80f324210cfe192801905320a841fc8f8914510c9600c82a10532520429890b1059b1b1c17d429980320a62150c02300ea0a841668325067e0f4c978949315a10cfe55888a315710c9655386e9153d0b36011801900ea2744a4989d685430064150832515764b143f788130c5a166c02893a5276d0a86011801900ea263426e89d10bde0fe4332943d0a6214ec37f89dd08c60b3214cc02313dd096618f82a0831f063c01241a980462cb200cc0190046096414c81a9154a2c0459588a5161d0a6612c80190046)) (q (ReplayFast.packedGroup 6 0x37c47088e0906c2378a06cc00500a216ac02381e702c6036209dce5b05f60efc363915c81b307d410280d8826f104417d4115821a0452096ce190e2e3c9208ac8b51d4e3ab438d8f2e821b1bb44148ea71e421c8475740b59c1202d470840fd811203ce00193650dfa22e2078c7390e1a2f4a05ac7170001018e2df806301e202d42438ed681e3124c9f240d9a7d6038c055821e815b000c508838b143d020e0ae819103cd011e1798015815a0a3c023800500a2179c2d581d3210a0fbc0028051033600540fa84110106087a056c0470bce001402885ab03a6421446f80830bce16ac30883ef0dfa08340a68f4903a6066c7a58089200a04b436687010e721c2439b85cf09a6065c8b582b505664d4c32f837b0d0a02b408686f507a21c9442988590fa21fc41958861048a2c32056cbab11ce3d2c39288531ea60362041c19b0b21011e02d8038800b000c002916301e10016041802b010600149f18046800b03cc0238005015a03f47e0810d96420fe43148bb281fb41a45058ba905722e9a06cd32117b102b60448082800b036404180ad01fa011c08680050dea0e2c08a825b0576035c0b18ea9201e417c1fa886701662d5c3e29128822b2c9c583808d87ea0232086c04707f200141ae82771d5103f604180ad008e03f47e08b2c81fb011c5e180051eda2d7424c87d6815b02b41c5839d087d02b60238fbf1ece2cb437a83dd021a020c02386fd000a2d74461885f10ce3d343e286a70be2011c2f3856503ea1a64131839d0622158c2ea80ad077a0efc07e83b305564f8c5ec40ad8bce396c10680ad02c6038c27c8e1681eb10241318291078a03d2086c0831ece03cc50e810d13ca0e2c37a88c30d4e246c8b080c6821b03cc50e915b13f903f62048263073a0dbc1b881750e6e3e4c10e40f58e6e0b92079c083008e00162b281f507de074c46d832f002a0012041c08301b30bb4023409b80062dba046c3dd083226142e0829e8107480c023c047010602348b18b78811b020c015809b0106011c04680d907ae458c0148b2081b3020c0239163175502360419163008e283a041c003008e020c0a580b7140d020e02380d91ece424c7d0926701060fa41f8808d02ca451c1d0866120f6412417180f32625023646f808c810703642098fa12126159404183ed0cc204da041c00301060362079c1931eb10366001804701b22eec5168cf117e245441798b6e81b3000c06c40b7800602da06cc0d901e302dc01c40e980062f8206cc003175a000c1eb8a1100522c8a062c003177502360018b5114224d94144915125ee49a45db4047808e031404640d78d4e1a945b340c5858e026e46f82fa811b000c0468b9a8123000c5e6915116b102360018047062a020e0fa8f672126104c0c6803900b60fc41f4808311be03a45b586b7079a4d5c3818e188107000c5e6915111be2d6202dc0030aed011e041804700b602241c586f5162a2cc4124859f109d020e041805b07f217c41ee94152572177c5c9934f1e962d12041c05b008e022437a838b1446167c345872b0ebe28143f5824880b7011c015805a80eb1a9c07e405b80b6011c17d83dd1e962f64916868b01122f5202dc04700562872023c0031736000c01c8b3b00064d9c0768749080e0bcc1f483150aca07d402d80470bd23ebc85e8a25027605741e6808d0ac5011e001804710be3d3492c8bd080b7101c2b281f50736016c2f48faf217a28940ae80d90ac60994188405b80060e6c1ff85f103e60c5437e86f507ba2dac02386b710be21947598d231e9a1f243e9929d043a510c6738175029a0ec4196829d16dd013e0018bd0808f000c93a8fa88073000c51640298be24ae2013c1fb022900661f58397051607ac1848c2904ce0622002c10b0009000e1938002800b431436380f2800700a4013800503fe011c59080290332000c00281ff008e00e42f7809103fe045c1fb88a70bb643f402783190d3a03d451a4005800600a401380050292006446889e88033001401c8002800b00a40cc8003000a09341948018800b00a40018199000a2474a3c84d1033100162f780750032295c47689c28007000c0ff80470052016c5d5400380520664013805b0006052458e87351415000e0148199004e016c0018005018a2cb2001c02900b6000c48e801914f1001600280290332009c02d8083154a276c1618928810700a40138f4b01e100160148199004e016c04180d7123a016c0148027000a176ca08882d1e9a2cb41f7891d0052066402d87972462282c5098165072e026a06bcaa513b608c4572405f8816268a002c0050bb62a2452589c701ae29aa029c14302dd00a6014805b0be6207c380810d0052207c380867d00b617cc596821707e61d02014c02900a6016c545402983fe00a40d080910bb6017c0d2819521cd06968a9885f0fe6068404883dd0032016c52d8a8d06be016c2f981a5149646343a48c25034d06960f98159034d068600c805b0be60c543f9805102b206a202fc01900b617cc2ed805f14721fcc0d28a3f0dea0e2c086870d09fa28da02fc05f1f82017c02d824b003206840ef94930dea4a844de41dfa1ea271a02fc05f2332017c00c831500b60bf48c681a9874e105c21f41a794d60a4c54241a5834e28e20d0c01914860064a498a5a81e3006403a8a57138606a452340ef9f1e) (q (ReplayFast.packedGroup 6 0x2f2a181c6a7043d0c060b686fd057234d2151c66921a50a6605f829901762b92112ca2315da4c5c5f2411f823e371202ac055007a07fe02d830280ab015418180fd24420bcc04d405586020314888918d1f820c340ff82250bc60a8c02a430d9ef203f205fc0bd017e2aea181d19900710c068cc814a85ff2f6405e8ae685fb0fdc144864311d10bae1ca91f885cb0fac97692550dda0d1a171cd99195e06dc6ae42e19b1231dc0df8e9a85bb1abc16e42df859a11e465142dd888a4182166c2c7044e123c23b8c8e844f124c2488226858f170c9d9849508fe3bba161ce071b9e072463342bd8b92183a129c31104a509ae13588d9128610d2154c581093e46fa153cd6b036e34c214ecda727410a4e0e3817716690a4620f86170fd10a2e1fc8276838b07246b441bb8ba606ec0db81c51ad106ee63081bb18990a1e5c483ff165909de1eb92be84030fe49ef82010166053415e813884d72364135848708de323a135cc8308f63b0a133c0d911cd08ee2e5860e84634534842422187aa48f20f5c079278106a68b1801d0041069e2b0816e828317c40a041a58a3a088485f851b249506868449120833f1bd45a741998852065615a8038829702dc01c410783ee0b5416f810681eb3d5472c40f185da0bcc17c80f505220ad42118429084e0a2c3538291033e03c405980bf1f5e0692078c28b05220ad4353819f03ea1a9c14880b70296230c37a886725ee1d84143887f079a0654078874500021aec3688719087d03c614880b702964d64078881104ed03c60fa80050146066407881e4833f49c40d040f585f20bcc176819f00561d1c93f87470d6e2d0c48480f48347151c2f288832355067e3a386a705e610ba0bed3f70ee9009e0fb80268213179489540f5a4fe039466586a70d4a2d0a079c0f31a8a06dc63c40f3837a06e462540cb8d4e2ae2056c6a50d4e2c1201ec03d058e0d6c01c407d9cc61cb201ec2f3058e0ad41f882c705561adc056921507e20084202909b10360b1c0848507007a032c13582b300f9032e214817c807b00fc01e9442815b0d6c028800501964d4435082f301e60fa41f888ef015a0822079c0cb06b601440028405035e13ba065c40509de0d6c0288005033e068c7cb835b00a200140cf81a30fee008416380f32886032c83d80f482fb373463281c31a6503d62d981b107260062079c1a306b60144002819f0fee0084163810904d60062056c4051036004427740198b660a9c159875880070b0c00181a70449000e149800301e61cf405b8051000a06a2001c26705260f5415480030e1a014405680b7053a08c42f8801902fa0a4200cc69900320b640f540ad80a2099c14980ad04760ad41fc85f125720b3420e87e71e9a48fc10c80eb02ea03d2001d0c50552099c1ea8293081a0dec00182dd0e7a02dc6be8051046205d42f8924685bb016c056423b871608ea154cf670525099e13380f285270aa413382a9070a02dc14941a7834e0e2c05b821a859b0e2c0a54267816e099a161c38f01d10b061eb90fe85774104307400380060cca15cc003263500860018020856f000c52942b580064d9a159c00326c90aae0018b6a8553000c5d242a38006497214fc00314c90a7600188968527000c50d42918006281a145c003169109de0018a7484cf000c50f426380062faa12dc00317e109360018b3a8497000c54d424580062e6a120c003155908ee0018b228463000c4f8422580062a3a10fc00316a1086e0018a82842f000c5d6420580062a1a0ffc003148107ae00189fe83bf000c58541d380062b5a0d4c00313c5069e00189ce834b000c5cb41a180062b320ccc0031739065e0018a26832b000c5c8419380062d92077c807089d02d607780b4825331b40db8d38815302a4094931c8107179c7b9808283231d440268892831b16a43584189a1e21bec2da86fb099e179c285843b044208948e880771f1608320b2c42522e60eec40b820a82c701b423541498a42369a08fcc591b3a00b46d882850cde058c6e1811f19ea23e40a4411f9b3a316408f81499b8e12cc8d68148823f03ac337802d181211ec75c90292032425c4008117023e0fec7d88cc1015242346e686452012090c14482a305fe1b2c1dc416388ea192c01690d10cde1fd20a4cd9d1b9a19141148837198209043d380b11ba21944348906b0ce6373c00086930db6242a09dc5e723d504de0f9831681fb000c57b40d9a332036407e873b155203648ad80fd95a60b6459040d981fa03648cc813715e90406a298881000103f607e80618006018207ec0d901fa3e3442f886b0faa1fc412481371ece0404849817522262e0209bc38b1f1a21ac3f8901304922c1c085c2eb162903f606c91991552153c08580fd15d9042e1fc85af0662183a07ec6f50716167c345872b10b21fc412482ef159103665dc8ad323322d3c59085f1022e256418c82eb16f1020e079800500a216ac04182810dfa09f441f4083800a014407985ab229e001402880f30b5603642f38083210a011c0fa92630776147c28c87450baa162c0f3816302160bea06cc00500a203cc2d5914f01e6001402885ab0bce421402380d904fe001402881f503da07bc7eb81630422135c166852e81b303cc07e800500a221ec37e85ab0bce421402381f50cc620fc09b813b01b23f5c0578fcf18d2) (ReplayFast.packedGroup 6 0x5cc028420f849a151c34e86a7250a2c1a0a8c10b149e0e3c20f87e9049a50fc554854707ae3d4c007873326d22c1a0a0c3d7018e27bc0858a4f071e107c3f687610efa1fa47a987e7103a0934092812300fe02cc8d5869d0da61b5c80787330d761c4438e85bb06a2171c22b85711671043e93f824c8217105406389ef049a0a3c554810f02162ccc12688bf1629043e20a80c713de09341478aa924420b9c583410b818e27bc94d879b10d65212063c10b160e043c590824d018e2c540a08747165a1a9c1c582fc828309340858b07021e3f3459986a90d361bf435b8f34818f042c583810f164209347df87470d362cb435388c30e760e2c063891b22c22aa2085c24d05ee2cb472f8aa9021e2c847c6886b0fe20924085410f821e0be4596410f860a0934087801d155215543538f7d10be219c43587c90f8a1fc48fe8a4f06be2c5414483f722da21bc0598239099e0912087c24d16661a9417a8b0702a2179c1f68141021d05460a88aa8828306a4107838f02810b061c282c085170d140a6828a84b718c492642458746027409c80eb01fe03e416882cb055a1aec12a912503ca149c83a828480c3018417a82f923320914074801d06c5091617c82ef23320914074824d04b60ffc3144363813603f416c824c81cf07940f7819301ce40bc8d18d8302710d862f881791e9a20748cd857301d6144a1aec54b12a90d6e2d580d8869b0d346f68e03060e37721acc35906560ccc6fb43599bb60b546ec435784ee37e21a7ce0d1bce0ccc70a434d869a0c741998dd6869b37ac1868dda868f0d1c1a68ed1060e3c321a6c31706023b6a1a3cefd1d8e09dc779433fa2060cfa1a1cee104ee3c7a19fc0f91fb90cf623186828127126c04943378916024a19ac48d01250cce24480928663169c049432f8a7e024a196c48701250cae24280928653124404943278b3e024a192c48101250c7e23f8092863b11f4049431b88f6024a18cc47901250c5e23b8092862711d4049430d88e6024a183c47101250c06237809285c3125404942df8926024a16ac48f01250b363458092859300f412642318b5608c2161c03d00b50a8e25a8db480bb017415141a5894e0692147c1170105088e2c586e6810f017415187b710860b2433486930d81009e013822280b30164633847f091637bc8558de080b3319c04984bb094e12cc3468e07058637bc6f0805912da00bc70e80870ece1ecc805909500021b8442d82731b7909de241809284d70f8c80a8f7c83830704170411d98c637e408e8cfe8203040461741db851e0f9c20183cc80ff01fc04941498cea052423540bf83b602fa131c38f0ee507260f781b1004106ee0f381ba838307040e4864080c7018c2648092844f14cc04941c1992e07046294041812601046f342258cae408a110c2b306010316062879b10d63da405b82b2818b02dc0fe81b5018a48020aac155169d07c64808904832f131c11380928327130c1358092815f02bc049414181660582049c141012505ae24b80208283098c3a3814126da2eba0a0c2630e8e0c540b5814102da098c13b8d3882d7064c8ab816b0dfa3f3c712419382d60be415a819682d70504576874702d6488417c819682d70bcc0c94141812600ac131411191861bd442a4107899e151c36390c506a214ac088920681272f540a091990126041ca42886b0fe23f8c2708b10820f05ac0a091990126245c083416b82d60f5c0f883f7083a1fa4576943f04c507c60b58aed02824664049826305be2c420b5c26310e205060a083f702d62bb41eb841d0fd21e4c7a9826323b63964059869d235608920b5c41504c6020c548826303e205940a0838f083e1f9c7a68f4b16624ff45b08051144603b4411816b0d761bdc5e341f182820fdc083414181262e3a089c41d0fce07c411685e30e761fa43c98f4d2386050496340938126098c08985470441024e16a83f9059a0c340498aed0bc61e62049c2630226105404183070226024c110430d8226288a110c263059a0b5420a830d0bc62bb4041895b044200840bb92db178d0c3616a83f921fa0b32183c26304420b52089c11306be2f92089c2d507f2044c16642d59f822cc2166c2e716c10ae61ca861a82fb151c0d190df02fa4832146d27f004105962a3816483130a3479881891e6d0a3614687110e3a3caa146cf330e263c8a0c4c7171e51059687885e703ea0a34267816503110a362678547115e062213bc14d1cd60cf205fc9d7017e2b420edc1db1419080e05f8af101762d9a0ddc1bb0041031612582b90189041e3148be4814f041c16a9233035d00c6715940680531c3437b85ab033a1a0c28d8230800f0b642f185f107f207cc1eb92c70c52107413b925525da1f9c3f4869f1e9a08b43c9821923b6060c0bf80a70062001c10187570ea600a414684cd0eaa1efc36f831f060d005672f91630029088611082cd061a18e41fc87e70fd23d347a993fd290a2bbc5f38e5f16c600743538ea917610c361fc8a3b0352397c53d934f14b90b361eb80510be2470c01089c91ea200a4075862714d90886166805104420c32188cf4d0fce4c9a186c02105bf227499342cd87f2062c16682f514b90b3621983f907ae3d4ca42838f1e9e3fa45f3412f825e3e32163c3e50fc10a4ea3482b4844f0b1c166822705be32320e3c293038e))))) (q (q (q (ReplayFast.packedGroup 6 0x20664882e11df5012e00980610042012c2a78080811b32ac78e831f1e01020604e827f00c613b40cb404b80c2155c009802123321b64040824f00950206010801307460364030855704fe1b6417c86590cae495c13383db00ea04b2025d44d00c1004e030802123320bd404e82bb0096155c2d7860303da04fc30c81b3002601bc8a1816880970aec010809d00c2020404f804b035244d404e8061013e46640a9860b02820bd407f83ed10c6039c6e38227011a2d9a07fc14105ea1adc07f815f87be3a720a0c6fd05ea1adc17c807511ce0f4a07fc38507162e8a073c3ed06fa218a04fd19903da072403b809e8097027403082f50096153c058814108d619fc39f404ba332018404e815300f20bd4305860701623d1423582850c56039c025818507a102c600480ff07a1020604091990042018415d809d0806054c17a83b3032609ec17b81330c0e02c40af8075015a032c14580d882bf02740c980b105f209ec17a86b702be1d149f8826703a9057e17a86b7183a02740c980b104f6343c31183bf22420d140af85630baa135c2918168877f0bd435b82f904ce101478c41d585fa3c62099cc6d1bce03ee1898df4810301842a780610352466401082bb013a100c0a982f5022e064c13d827305ee46dc058813303aa10146d183c5077e0f2404083231b1231dc7498e8b01f639ca099c19301620bd48db84051b460d5c09983ed00ea218c364837d1d3d10160c991b705fa089c5b386a71c321c541ef44038576008404e8061233207b40e4813f036601bc1d9886c87db1a943538b548577008417a86b705de02741f680610b5607b40cd81c9057610043a88403080a32946428333195510162028ed905c23b7a202c335066e3c72201c0b10045100601a806087f71974250828485770724823858d07e2155c25884c10d1e013415d43f18ea20faa1f6c0610b56450c03085ab039205340f681750433466417a8075015a032c1eb83f9083a1f9c3f48f4d0f264cb410c43eb87d63244652830719090fae1f58ed9063e3b121f5c33706263bea1efcc79065a3a3a1eec1c90ea2018a1edc0d905f20bd435b82670dfa01d479643d39dca32c41968f1887a304e40a09402830b01cc07c8521055a00940ae818482a7113c3a88152879319143258ece878b368ca05803b18fd020662782430f4e1ebc3d9876b0102314c6398c8b105631da1dfcd93193a3bcc74080fb1da10bf617e8ec70636321a17ec32d05f90ee60f681c900c604fc8e043b5864a317a1d9c54f00c1032e55d86a9019501d617c82f500e90ec61828c5e875f3c2c77894091b210eb679182df1e210eae1d58edd1e220cb465443ab87563b541948c88875709dc19b8ca086e7318c1b98c6087530cc470643a79c020cb463643a19bce38041808df4872b379c70a832b1c010d66198802086ab0d3c304818786b2061a107c20f06aa37741808dec86ab0cac18c8dd6818b4dc407e8039018a07fa0e7c07f039d023637a808c85930f74461828906aa217a120c1a7217902ee0ef80f1059202ec12041d3818a074a107cde91bb20c346fc41ff82d607fc01083a1099e104c0fb85e52182083c7d08f85072a082a1d0c0550bca133c0fb877b21250e5e16686d482d705ac125414980e6052205dc0bb07010e562da85e5088e158c7e992fd0c4614b21c4c57d24ad0e0614488cc86ff05bca214379995e0ccc64443738666316a1b7cca9195e0c7464a436798ba0c1c62d436380024e7438d87191c050016002805086af3b4c77a8313193d0c166fc83351bb10b4612682d085fb324c1808c9c85ef495c7d240938566024a16eccf9064a33fa168cc5b18c60c3462e426f9bc637c41868e10849b09346ee83131bd9093619283351bad09266628325199108a6114866900ba1a4c3da87bd0de23422107d14f004106fe03c8374830f37741ab8e0282e7155c2d790f082a30b3436841418cf61494235810fa80204e2085cc591b9206fc6b140d18bca068c97e849f076d032621b93f704dd02162f3808481271bf46344085800a4244028400f801e2cb4068800f165a031c4f7824d010a454424b8b32810b003c0788b2c801f042c527838f083e1fa47a9800f290a2cca007c10b149e0e3c20f87e91ea6003c590869b1ef20214807400f821e024c0858a4f071e107c3f48f530f86003c20683950612050455483ed01920f5c35388bd2585050606389ef24420ae45834093818e27bc0858a4f071e107c3f4879303ea2aa48ed80b31815003e049800f164d024e0858a4f071e107c3f48f530dda403c7b480858d4e0324554400f87ea042c527838f083e1fa43c9800f160e3d2c5548f872402476c34e88a0801f043c12680c713de042c527838f083e1fb440687e7103a003c2dd85bd010a01441db93a508ae01fc1978331059a024a087c24d021e179406389ef0216293c1c7841f0fd23d4c3f3881d01d650fc55481f5217a156c0a0832f02a216ec107900f0dda1a6c1f68173160e037416e824705ce09245938e4f010a0144225818684931d341ca927a82e709340858a4f071e107c3f4943f15523d4c107900f0d360fb437681f507ae1f0c0b9840d072a0c249614173849a05442dd80c713de03ac2f2810b149e0e3c20f87e9287e2aa40fa90bd0ab6050419785470fce20743e48b270b0e0fd40428b1520b2) (ReplayFast.packedGroup 6 0x3b2c63f831f1d7d02c6058833706263bb2058cc8b060e325a050ce77062639ea04fce290b69023664e83371e1901d662f83131bd1018662d831b1bad015e009868f00ae017e113832f1451015e347832f007214c4328864d0211012e107860b0699007616680f48027012c00982f917be4664063805700be00741fc80130096226202fc01300960fe45dc82f5269e2db202bd199018e015c1fc805f05ea012c009818b16d9017e009804b15e9015e025809f0027017c030834900c2175c17a80b10d6e017c01a8013011a01d2009c01300ae0282058c06100be447a050c331059a3a9413f8f1c811b466417a80c701ae1ea203ec3b100fa316c1958c6280fb0b7c03e405f80c216a402b805f04fe023413d827305020b3408f90ab010231641968dc2811b01843058dd480bf017c03085a9011a0ecc1668013036a01f40509031235e02c42b084f70ea102c60c88060814337e4153831b0b0637b202fc0610b5202341d982cd00fa017c43d408d80c216a416680571b9609f403085a9059a318a040cdc704fe37e202bc01305f20e3c1c68bab00260e3c02582f917be015c0098387071e0be45e14057881a015a03ecddd065a0c1202bc30900260e3c1bd82f905ea1c3437b83711afa09c41398b5d05ea01841f0837b0d4e015c4258f530e5e1c5438f810d1c3232b42d48583209e093202bc6bb0da61b4429882cd0b524c8a025c08d0026470c02582f915ce0bd417c801323322d747be8cc310be2f647a691f506be0a1a025c05700960f64009808d11e201842d0919905f2230c35389710222217c43382cd0e021c0c3e487c50aae2f0c20682ef01421d145c482870d76416415f91308097012c02b8013011a23c417c8baa80af023400982f905ea470c5ae404ba332003c025806120f204d4059813b029a179c0a2801d0aca004c0da846d0c1e16d417c82f517b22d741f0914510ce1f1489880f71711012e00e919905ea02b4030813b029a0074009846d00e9004e8cc800f00ae004c06a80610026015c02585af05ea0bbc03e808107ae02e456482d30fd21e4c8ed80b3016102e617a808107ae018400980b90f622aea05cc07d05121a9c17a80610096015c2d780130aaa133c05880b30256210429587c30d76212c0a840b1912606848d5408180c2004c2aa805700fa0bbc2f2908505f20bd40588b5f17162ba41448f7d07023d7426783ff010102c617c82ef17120be457380610096015c2d782cd05f20274009855505ea2d741ff85f103e61a9c1448f7d04d60e0442f8867045e02cc06080b91e9a1f243b081390da203ac35f9259043a0b2c0bf818304c1020642f80b304721f24122407d80ae0bbc030804b05f20bd41ad8b890b3216bc47382cd16ba2eac57386a7026e178c03e405785f22a2c02b801300c249fc000804b0026018439b8351241a01cc09582a91fa5015e02b82f514c1015e1eb805707f207cc03082d90d4e4d3c058828901b202cc07388e90fce1fa43f6822d0fba1f0c7a987610dba21bc80780330de61c4412180810da1039e1eb8701070a1c5438c872f10ce1d8436886bb0e8a0eec2068e5b146d036635383d702c244c438a92f48163015c16c8061016206a451e40b180ae0fe49a782ef14cd015e17a91991486018435382ef148a0fdc7548a470352015a040c6bf0d7a187202bc2f52332290c51782f914963df443587f1002620841af8a44809701848a7801280470bf47798c9d06263b4200fc377037d004e0098061004202741ce804b0352007c2d793d500460ecc0c982730b5e4f0420682590f71008e03085af013a02041ce807900463d642a7807905ea015c23583d10cfe03e40c7837480af01cc087402385ea01847a2854f0161007e009804b00c206a4010809d073a3d8489284b9055a05340b3817500ae155c2a9821908ba008c00f80f904e61a3c7e18252804700841ce8f7107f60db4011405780c202740408f61224a0ab419f82f500ae1d4405791b707e1015e89284b902ea053410c404b80c2012c852801300c2012c010809d0102015c89a80d880af01842a78061004216bc009804b20ce0e7404e814101ce0a8c32e81e506da0a12025c0610026008404e808105f2154c025807500ae16bc30586fd11ce050478c8cb105460b7c796405780c20084009809d0102012c206839d1ec2145c0e480570a9e039e04e87510281015e04e80610392154c03a8c1d05f2155c87886fd11ce24fc1dc81711e3232c4673827304f601347438e711dca015c8cf40818b56056a025c061004203640b980610026008406c8553073a027443d804b0c1602040af80e7044e37ea073c38b1765020617a80d680970184010914301b1004e010804b0026020403085ab0b5e09fc1d182cd07b5027e17c8bde811b466400740818102012c01080610b5e004c13f8553059a383a040c04b004201842d785ab002607840d481e320be04d443d81410bce08341e7837b23320bd41f680ad10c60fd420c87e70faa3db4446404b80c2450c02584010096004c1bd802123320be417a83b3011a1adc04e827f0746020403188dd0dfa1d4471d81e7027205d485f80eb0a4a1d141f9809f0d36239c9418418813f3c6479682d51e49023603090850bae0dec8cc82f500ea02b406583d7083e1f9c3f48f4d0f2602741004081811a020418e83251949)) (q (ReplayFast.packedGroup 6 0x16bc2a58bd907c6104c11a80990a7248b42748685087a018a050c0e9016646ac17f409b9e82476a046c0e91ece2f0c3d29093022e104c8c4805103ee0cbc0468047059a0c9c3818f151e2e3c2411192570c0e09b485e844d0325023620980e903ee3d6c849851f0a321d0c3a282230c8d022e01485ad0679021e7898ed106663c32014c029002600e40ac82f3073644440ce80f1017603b419786f707061aec12a82cf0f9221241cb405d873a000c02e408185c20cdc771407986f232a2032c2710705017602c82a10d2101660018fa480af0bcc51486a503fa00e44fe80e50d6e030c3a38ce880ab36342b58f06808f000c3dc403b87fa48da01bc17706624dba017d163008d00b622f88c68047466401c82c31ece031200dc0031a1d005601e82f30175000e00d8015000609fc32986510c9e1a3c009828104e600bc6448ee91cf239440168d7f0f4e1ecc80590391dd600dc764851d0a3642fc0118ee6806f187c31190a3213a02e2017c64f0ca61944017810d01ce01546378c95007635fc032803680ab03540ca40378f4e1ecc805808b214602e465b834b0aca495a017c64f0ca6194428e851b00ae00bc19b8e210a3a193c329861f00aa00dc6e040559a42344c3c38054806f017401b8dae80af311c06c8c7480ab00dc0118dc0806f1ed47d88d7f1c49008e334805d1a7633ba00dc68f002a000c13f86530ca21934327863d1d7639247488eb500760a041398c7b1cea0c4c74c851d0a36345c1148eb6802b000c02b8e008007004c329805700060054305868f04fe1944327801b08ae008c14081110f4e1ecc08f82730141008e00d84570d1e194402b827f0006005430580fa8037015c13f8003002a182c6e3864d0ca2000c00a860b0212194c02b8da30c0e1d1c347827f0c9e37646fe8c151bd200ec83a81491afe359c67d87af0ed6008c01081bd18be09d400d4023836a16ac04184af1e8a317c0709071198d006e83a84af00da16ac1c190b7068a105a00ac2810d1e09fc32880c7000600542a785470c121d1c347827f0ca2193430f801b183a0fac28d802303da008401b8c5500fe07c413186f703d5008e7eb93f880371a3c328827f0006005407f851d0a3609cc02c801b00aa021c011405599ee0cdc6214023821e315a00dccfd04e6021c6dc40158006193c326827f00ae194c328868f0c7a368c08480150036008c09683c5011a35fc3d7876b00aa004c9d440559d9e3c2c6d08c9a80470424011809d00420cc46fb4023a75201e200dc2810d1e193c3288057011a194c31e827f025a19346ec87210045005600d80151d96008e6d1829b20fa1ebc3fd803b1e161a942214015803604243a38359022e042400a832700a24444011800f15e22f642f1941505162eca011c00f262e1384573401b82121d1c08b8da30046020c010807f0662006a011c11701ca0a040968203026e338a00dcf0b1d96325c09a934319c5000e347827f00ae19443278023002600e400d80550006101c14080f101621e9405d80ed010207040f6824a810342fc3a285250255015600980550071000e00182810259006e009803900360156179805a8037004c01c868f0ab2006c02d84070bd203f42eb85cd0046015c328864f0c42187c14082ed084e02040d280551f42030428f924d0566203c3a2401b80261a3c2ac802304fe194c328864d0c9e18843a48407099e144404d804500720a0407882ed084e08cc00d80bb01da02dc02282b302de041407b409b868a0acc14080f480f33a7478c87211e15008e0098749004609fc02b86530ca21934327868f0ab2026c8bb807903f60f2c0fa83c1183a0d04179830301be01141598c2d18060c84615409b8ab2175c2f480fd05e616c402a8081807203c405d80ed10a2026a03cc0230d1e15643a4840704fe194c328864d0c9e188485e917700f203741f482ed106a0f3404085b910ea09cc3824081800a16da03cc74905da1a3c01185590ca219348bb874905e64fdc85e84cf00f21cdc42e857d071214bc2db8f6725d501e632680230e921a3c2ac865122ee02cc20380570d0a1d1435d86d510961e4c8ed80fc80471d2414080570d0a020432980570ca20f1409c8407082a368c347864d0c9e188431e8141193a008c83a8d9300f20c541908d5505e60bb421382ab0036033c28684cf040d01e60de82430f5a1f6c72283911d020d4c03c85811e35050609c865300ae368c191801305e600e405b83028273105432980571b4609fc328864d0c9e1a3c30f8e9d1d9e3c6401d83231afe1eb43ed828104e6326c73f8313066e39141d741378e42339209ac4e3054a2d9a096ce8b1d360cdc63b408d811a3b4203ac0751bb103ee7458e93050203ea095cd151a361c5468e40a1814231ca08fc0b100ca20ac851808b06960d5c92b858518a60c4c6c541119b460f140118d7f1d163a4c07dc31318ed035606a80fb10ed039e0738cb4821f0cdc6d9410d9cfa0c4c63a40ff81f2318443b83131bd503e61b38337063e375a07bcd1f1a320a0419b8c4481eb378c63483371c11031e6e48c59066e370a02cc0591c0d030606380c081cf3ba41898f0481b331ec6598cb5191231bc02e803b2489035606a831f066e3b2206acc95060e3222063c0c7190e0c1c64940c7863e0cdc76340c19db63bf41898ca68173019423040b18162) (ReplayFast.packedGroup 6 0xc341928c88810f32bc1898ee2805701ec38382df05c5009627d801300460094049805f059a37e2012c2b1238e056c012851d030d0096843815b004a037402f91c7005604dc09a806300da021c1bb858d045614aa015c0250042471c198802b016a380c19a8c60816b056c28a91c702c20574843806d240e02d20b0cc0f18320ccc60d415ba38e0d32012d1c7069a00948e3816902c100968e38025011e056a0b0c06302c201cc036815b89f611aa06ed1c70562056c06e417f886e401a0b4c17f02d20dca0bfc09306e60b8419a802a82d3380c19b8ddc810f0294043809700420cc478787111e1105860b48160803305fc140801882ff19c430f827f050207bc085845082df03340954139804a028c04b80cd00e2113a012c281027205bc13e80cd0146023c04b802501220d3a012c51511ae00940fd8fe706c505f6066807082e702447eb416f8502028c066834c8273028c09c80cd0156028c0ad4139819a04e20b4c16f05aa05a20b7c16f062e09dc761416f9d9a0c1c777416982c20c741998ebe82cf19d401141658982006209cc0e90046173c23340e9804601642c74087810e0d0c16a832b1db502660118059097901ce06680e900ee02640b9807302ca059a04cc0e900e60594066806303ba074409c90cd019a20fa039c0e900ee05a40b98073019a05a40b790cd06c501ce0b4816f019a07a40748077013205cc08a84bf068e01cc390816082e713ec0518022822b163408a416f81d201dc04c80cd01460a0c0ad4169819a03a403b8169238e4c8c066827f03dd05a606680e900ee018c0b3c64d09f64b343484165809a3f62039c16502ce0c5c03941679d160c1c74941659d2a3a6c1808e8c82c305847658ec106323b5a0b0c1611dda0c34784416186020cac77c401582ca00520afc2d70029057632380148097012c00a415b86aa00520acc36100290346068801482af0d7400a41538c5e00520a8c28d0029041e08380148107020c00a414b831a00520a4c17d0029051666980148283430400a413b8346005209cc231002904de15e8014826b08ec00a412fa1220052096c13b002904ae3f280148247064400a412191660052069c0d3002900d601a8014823f21dc00a4117885a0052088c8930029043ea1f801482170d4400a4109876e0052082d249002903fe7f4801481fb50cc00a40fba04a005207cd27f002903de7e6801481eb507c00a40f39cd60052078d20d002903a6842801481cf44e400a40e1a0be005206ec34900290366831801481ab3fbc00a40cf9fa60052066c5ab0029031e2d48014818b16bc00a40c38e8e0052060c551002902ee2a58014816f151c00a40b18c2a0052057c611002902ae30780148143183400a40938c160052048c6090029022e30380148113181400a40858bce005203bc5e5002901ce13b8e8880e3453c00a4065a3560052029c0530ba9016e3098014809f00541f790ee80731314057402f9e920052015c873002900a601580148047000c348401981f231846f583131bb5005600a80130071005602d80290032008c0278015062a1bf4159805b056a10a412e402380b603f401482f3022e008c01780f100ca022c0284065825e0052014c02902d6016a017d22103bd005605b8293042e0bcc10f9221002a03f2014c05b002a06d405b822103a500560158014803300547358e5d008a179c08b83e903ea00bc0429163000a42140ae84f3011210a421185ab0c8e00a467684d30156084401281ed00da0a04025401585e6006405b811701e200541ff803d00e6065421182c5033201c410a817500c901c601387a30efa049419780a30125006601e82f300e603c41628027022e02dc00c87a30efa04840598faf288608f40504019802a03c41ff803d05e601cc08b8195042a05d400c4027822e00f403d802b004e00140b5807f00e202c407881990362024409f8437016e0dfc00a81ad069603b403b40b180e200ac08b8027000a05ac03d803d02ea06f415b8399021501de828833b0ef201dc679935d19f101c60158117004e00142d94027822e00ac0a586fd00560acc01380f1002a03b4681402781d600ac08b83e9016e02c417982ed074a0acc37e8195004e108c0388064816300ac05b80b1022e0fa401e81f50176008415986fd0182082469a81b71ae241cc72786ad03b64122060c02b016e045c01e82ed047902ee01580b707d207d42f48803102e0902058c11705da0bcc045814b007a002c9ad837f253a08f440140a185561adc0398d00812301ec08581bd038901ce07880ed017501c67d78803102e033409f904d004a066c0024065800a424c01c80b70dfa0acc681935b004e3ebc0ab87f7065e011c03990e11bfa337c13740278d6e0aac70b4019884e004c01c82f3002a009c009803901e203b405b8019053e0814164821a8033004c01c80b701e207d403288030bd2205c85e81a70031019635b82ab1ada0242013c013007203c400a80ed05e6424c21482c5084e108c1a5816b016e009c0bc805100ca0e0c37b8265061e1fdc35b82ab01e608f46804027802600e405b80f1002a03b41ff82c519d608549ad800b0f460dfc3be80b3004e048c0388073065e35849ae8d648133195c81a401d803a02360098a1c803b03a41478ae7011a0bfc05093d10d3a0cbc00e408d811a03a41478ae727a2))) (q (q (ReplayFast.packedGroup 6 0xca045c1b91d323aec0458e74811f50dc0474089805602c2040c751003e010c0404031803e3f540218031010313940ce40318032007a015c01f008602dc227401f803e00240158081011200c470a4089803e00ac04480090b321a1404e808717f2027a04ec335023d02060d08079026e008203cc1291ae900ae00f80790d0a020463680090d0a0cd416f8ed518760274004802a813b05842da407980f232bc0ca8db5074e322203cce0100f202741968de6813b06546da4079865a007c00481a500f200ae0108751005501e600f80090b6a30fc0b08080803f007c1d58079013a028478b8329195d028617082d5194102761d58079075a32a203cc0a100ee36d200fc01f00f202bc791809d19520c940b48efe815f007c05780b506de0b8418f8f02816b05a403c40af803e01e404ec1830311007e00f8013015e0264028809d00b23caa057c01f002635d42b4809900a1007e00981670132014402c801e815700140b54045808a501406f409d8ade159c6cb4097802605fc028810100b201f41a6408f82120082045c185214501f600485b480cf0024055405f819e127c088405d8662073a02ac51f0255005e0388009818a002400d8167021636d402a8061012604ca004c00900ba033428d8093002d0176004809300aa031402e8c6c8013017c0628055019a003403e84ed0012305416f8bf680bf031402a80cd1bf2004c02f8c1b001a002403e405583b2015200bc8c10126022428a851b002d017670a83251be9005e39f801704d1012e051804b027201540388019004a01b48818f45131204e404e832700a1012e0258059013a01542ca810100a1012e00c805500e203bc0254055813a0014041801901160314066909300ba015405a80430946089408481110292019c173904a80bb024c06280cd003612bc02c814f00be064a02ac0c50032012c06280cd013a424c00c816300da440c04b90af00ba017c02a405d818a022c04980f120060504083904a80ab00640f180c5019a05ba00fc0551dfd006604e81390146023c1ce801f011e028c02e8019073a07a41a68d9b107d023e00c8051014602bc03b8d0d011e0bdc1bb834c811f02c439f851b020100660518019011e146c1bb873e811f028c00c806302e6010200cc0a3003205741d0406380b2006c39f4019811e028c7a281a2800b006403180c50186001407480610502068c10740e9800a030c03180c501d20a0408a804081d303a403180c5000a045416840e980c6001406180c50063008c33a8132800b018c0628005054642ac0c7400580c603140ad800503ee4d4440d80b70315001603180c502b646b41d280c301d200c437e801302fa33b4715800502460f041f3818703ca04d408c813b0315048e03180c502b60e9406180e900621bf4009817d19da38ac09180190856361c1e3818703ca415c09a811880630f94018411998da05c4a14824905ba0464816417d80c6056c0b9c0b70169056e03180c5018606d407c815a82df024c6e384af06ee165c6fc406180c2059c03e415b854602d40ad800c800b006400980048247006409182f10009048e09180b702dd05c67088df1064a31b20b7c12302af01dc0734153899e0c2a091c2f105d2018c062805f0d6e03940918dfb198e080c9d4412380c6024c7df406380c604aa074c3bd24d9018e03180d502a6146c140807701460246686834c80c70064009800501d201c404880f50176055c2e68063032e10a423281ef03da04fc026880902e206cc31285428123024400c807101d213b403181158a360352048c01900e203a40cb803902a602442828697089a048c0f7839b24ae0622074c105025602ec02c4019819a04540b780e90132008c2c48018822b04e41d28114825f1bd45694115822a05cc03b81bf025d05ce06681ef03da066c08a82ad03f605bc9ea817300f1045606681ed03de05f437e816f0ea2045401c41bf819a01c406681ef03da066c15681fb02de05ce9ea83dd02e600e20b7c0bb02dd06ee0098050835715fc0d541b7920e276a0d8c0c500e1044e1fc81128353033409c8062801b00340d44075831e0424085800d1bf20ed47e2406180c201d20c9c0cd00a20764128418f8036042a0aec0f9016900360c7831b05be37b2004c07702ba140c88b8193001a002414e41a99bd20ed46fc41a7865a0cac65741a599120b7c77141a39c02385419582df1bce128c63641a1a35e061a0a7c4cf029e042a0c5c51903150676a1b810883333ddc09a419580ee016a0c9c4f5238d06460498c6c831f318c18c8c5c81030644040818f063632ba0c8cf171dee0c94650418f86320202030c06106020cb462e418781121d4402684ff09e238bc2ea8623030e050c0668562831b02dc010418b8112175481786230899061e026814310ae4fa20c2cf6323a5060e05b869682d302dc85f8751037505862bd814082bb01940a0804908a6188c30f87bb0ac5056e01080cd09d904de04980f8826b022483b8515115102d625b8d0c8067115c140827104f209f469e8d531a7e350c18b80b50cde356484080431aee356ca1b8d270c920c8c69d87b51f6235fc11f8033053632e4084934281bb0c7418683191a923544840827d1aaa1c7c6a040b5816a0c641958d46816b35341808d4a81033c0c16f8c9480f301e40408f23066a3b72043cdf5010e) (ReplayFast.packedGroup 6 0x562f880050116008400a936b01d603b407886c714e10056002808b00522a2a001c0050116000c00a8020800704f4002808b04260cc403f802502ce006c08580030aca05e400b8007028e2fa404b80af1acd005e00c814718d9001e62f809318c1000e198802502ce006c0858003027a001422680170056001c1dd8046805701fc402802b02ee0ff401b80ed0f41005e0b38df502ce020c6f44007804619dc0038db7012636e2003c0230cee39e4011867702ce022c0428019005a0432002c007000a005c01981bb0662009402c801b00fe04f42f891c3026e035401840338176084c0dd8179238600cc57381b5018601ac7008d7501de06b40988ad0806701dc0738ae6802f00d40028007002d009616680331c29005e09e801700fe0cc41668045004a032c173803300361bdc56480ed01fe1ddc7a6803b15b900ce1668e030126003200bc0b700d20032002c007147a001457383f9002e18a4578400d859a04f46fc4007800e07f401c800d006601f4038800c806701c4267807711ae02dc004804b00c201d40b384691b4e02045fb8c150066040a025c077028a027411280ce801b003406182cd008b018c70a400d808a0fe4092800c8073001c0fe80390096039402f813901e21b1c070405fa8be012e01a81bb009602ec01c806507c607f4089806f17b203bc663404b83021adc03b80cf019a127c0384039807201dc00281fd0426030c7f6803501fa1b0c0dd80ab01a21acc0bc809f019235d201cc00d017a035c90b400d820e2d9a003c213001a00e4003800507ce008408d8f79022e030c082803503762e4c5d98179023235d43cf81ad06d20d948594007801a001c022c11b17b100e600680070072008408d809480730bcc003807f027a07f409d809a801701fc09e8c5e800f002c00381ba80170b9c02283110016012c0ba803901da0b3467f801b00b2137c011403987f200e2025c3f9042a03b401cc1251725002e1fc821301d608540ba800b089e00e4010811f066201fc0258c608073002c2278009013206a428e80910071011600380350375003607c80e900da02dc109801700e201cc02f801b001a04240228081816e0b3408e400d823e1494006405f80e2133c05b810b01e20444005805e80e71b1c862810b01e219fc2c088b680db133c05b8077042601b400480db010201cc05093a501ba027439b8132810306ec003808081b7036c22380ce810317c407d8f4d02460b9c5c4406d83fa00d40dd85f1000e020454580fb05721e42003c25f000d016e060805a80d3059c0c7402d80d200b2022c129008901763528666808b01b406740138026011202bc05d00ad051e009817e804f009c02b402d802600b204dc09b00ad034600980d08193004c064414580260a5a09ec32f00ad047608e805680ff01fc02b40bf802602fa09dc2ff00ad04e6009813a826f47dc02b4135852a015a099c013078504ae45580568253004c2724125a592015a091d2af00ad002e009800a823f004c4c7411ba62e015a08cd2a300ad04568f080568223004c8ef4107a442015a081cf9f00ad0406009903c81ff049402b40ed81da015a05ec0bd00ad03de08d805681df14e402b40e580260392071c01301c5038600982fa811b037c0704083812637aa012c0251bf6024c702404b8322018200ac1f5002a012c03840578106004c014808d00ae2782041c013143a004c0468083004228a495a94848107004c07b8f6701063f0422c40838106004c07b8f671431020e0098385011a28a404185e103f1020e00980f71ece1054041808d145227641fa86a501dd03de00984150106023451480f709c2274207bc013011a28a431a89fd0bc2521443587f128ee3f8c07b82e700260234514948510d61fc47f189e7282a280207bc2b900260b9c50140ef8026023451485df05810236038801301de28ac07b8009011a27348e1800e81df03dc063804b078e03ba07bc013260a0054004808d139a2784502838f07ee03fa025c01300fa02dc267800900ee05046d39173020e263c02540ef859a011c60d408d811a03a606180f881bf004c44f40518aca014203ac0b700e9037603b81d6819b02dc3b640c5828e06aa05cc0090c0502d60048198803b001400e40b1818e4a5a057c00912d5029e060850a814b030c9b640a181762cba04fc0b7221d027605b90de812b00145ec408f8dc638ca045c013000a020a044c40f014d01b6009806d08bd02060b682570dfa239c69a406f80260a640db8a2880d73de418a812f0dfa030c7124051802635d40e3817b09b605e498b8aa2809702dc0638074809318c43118009028e133c05b852900de06ac1058447028a1e2406740438026286456e93171791010604288568067012409e4031a18a2b12015c75b0171007e0d381a48033010c00f827d036a00cc01880130032007c015803f09520102015c02b1ae9010e018801f00960632019c281003d00c600f804b02a2004c00f80191aea02c41d0839500da0a0c85b802b9baa06e469c4019803e006407b8d0c8033007c00c801f04fa007c02180a500d613940158d75010200c42b284ab1eca014404480331d0a30cc7584089803e35d418c80dd1d4230cc74140519d323c1438f8f028063020400f8043014a01aca1b84e5006200ac6ba809501124204028808f020605ec0458d4f0632)) (q (ReplayFast.packedGroup 5 0x3402c801b2496004a000c019000a000c07981b50002002c40d93510022031c0d78007001e055c080400f800a002c00180f3002d002e0008021000e003c063800a801f00640018021000a06d40d680c300f1001e05d8531000d00060008015001d006600282f300321bf40018021003e008c0128c69038634d2012c005000603cc0978107033d008e37e8005000603cc6e8812f1a56041c0aa401f8732001200cc005002646349a8881b03ee000c0da83e507260b1c18485430112091c12d865a802700040074003800a030c0da800302da008400980048007008400280030027009c63640038032000c0dd80050726007c0da930d1fbe4d44028800500ee03040734003800a0f949448019003e06d4179930d002641440018001004204d405686b7197a31040de8ce0803f01f41d44019805200946cd83a900fe00849c98023003e328404380b5003100a601283a9000a0f940da8029251200ac02c80230cee0ce422a8018805714242c2801880530e7c0024025804206d401284eb01a500960108025009a034a012c1b527d202c2010c001001e00149a8881b007a030c08280150b0a01f406c80770152005e03582f3014a030c01e80e90d6e218c05f8ce8802b001406a805510350016000800f000a3f040704011827a001e03f8331004a0a04003400580220e3c0028015024e015a00ac78f06d50016002807701b60b6a002c00502be00441c7829115e10046002815f15cd001e0038c6c800b0014008838f083e043c3f4400580220e3c20f87e90f263d4c1ea85e324021ccc0a68011071e107c3f48793000a07f402e82eb0bc6476c123804301660fd4172401182362f640028011037616847bc8bab00ee091c15c8bc3070e05ec3818795227605343768153217500460a5833100d20092002c10716ba0f8c1c7841f0fd21e4c08a8107021e2d9a001c07700b500061098005010a07d40458003002a005c0bc91c3004203d400080290282031481784650091000604586b9010a133c05381790b4215940fa8213029a00440a080530ab6050c047913f046e05646b8800108ca1e3438a81cd1ac90046828801108ca0422010c0170aca022c10980210056013c046402ba38605e4014c0f3025a1bf44738d708043005c0bc85a10aca02ec0428213029a00a4015802100f600fc0e5878d1e9a466c07580f51ace12b407b85291976135c07140218426005c2b28029005602ec0bc8c4d004e0082015c08b086e037c09f80408053005c05d802907de159404581f5042600840d68437209a1d34157802e8043470c0bc8d6701de2f6200bc085002d00560018005010a005400bc1210375) (q (ReplayFast.packedGroup 2 0x1d1428f8002800b004c7d080eb212605d4006800702560012006c013003a0002003c00b000e2b743ec8ad2800b00040098007000a0074578873b1765002e0008f67002500260048000800f022c000400580ee02dc0338001802600040ff40038006028c0d88fa1249614940cb816508ba013413f80b88007) (ReplayFast.packedGroup 1 0x30026444400040038026002400084131f4200143808002800b002c0098001000e00149d38413224208d2003c0090002004c7d084130007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30479 : (runProg 6 (evenMask 217) (s30479,get4 s30479 0) p30479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h88 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),Z4813,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z162 u20 20),Z4008,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4985,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1828,Z6841,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7609,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨(R u29 Z1260 29),Z5211,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1965,(R (R Z7077 u16 16) u80 80),Z1965,Z1965⟩,⟨Z2999,Z7782,Z2999,Z2999⟩⟩,⟨⟨Z529,(R (R Z4526 u42 42) u106 106),Z529,Z529⟩,⟨(R u60 Z1417 60),(R (R Z5525 u42 42) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2223,Z7316,Z2223,Z2223⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4859,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6341 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4062,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,Z5060,Z1105,Z1105⟩,⟨Z1847,(R Z6862 u64 64),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7711 u64 64),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4341 u42 42) u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1321,(R (R Z5240 u42 42) u106 106),Z1321,Z1321⟩,⟨(R u103 Z2016 103),(R Z7157 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3068 60),Z7821,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z551,(R (R Z4595 u42 42) u106 106),Z551,Z551⟩,⟨Z1451,Z5588,Z1451,Z1451⟩,⟨(R u60 Z2252 60),(R (R Z7402 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z906 u20 20),Z4916,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1736 u42 42),Z6726,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2526 49),Z7517,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z264,Z4132,Z264,Z264⟩,⟨(R u88 Z1137 88),Z5102,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1866,(R (R Z6935 u16 16) u80 80),Z1866,Z1866⟩,⟨(R (R Z2813 u39 39) u63 63),Z7734,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4393 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5419,Z1355,Z1355⟩,⟨(R u56 Z2050 56),Z7240,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z575,Z4737,Z575,Z575⟩,⟨(R u93 Z1487 93),Z5654,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),(R (R Z4959 u42 42) u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1791 u39 39),(R (R Z6786 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z7548,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z295,Z4170,Z295,Z295⟩,⟨Z1190,Z5133,Z1190,Z1190⟩,⟨Z1940,Z6987,Z1940,Z1940⟩,⟨(R u113 Z2921 113),Z7756,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z491,Z4446,Z491,Z491⟩,⟨Z1385,(R (R Z5466 u42 42) u106 106),Z1385,Z1385⟩,⟨(R u109 Z2122 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3335⟩,⟨⟨Z607,(R (R Z4761 u42 42) u106 106),Z607,Z607⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5733 u42 42) u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2338 45),(R (R Z7449 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z4826,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6305 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,(R (R Z7471 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R Z166 u20 20),Z4016,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1044 29),Z5003,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z6847 u64 64),Z1832,Z1832⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7688,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4231,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),Z5216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z7082,Z1971,Z1971⟩,⟨(R u127 Z3042 127),Z7797,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z534,Z4533,Z534,Z534⟩,⟨Z1425,(R (R Z5535 u42 42) u106 106),Z1425,Z1425⟩,⟨Z2230,Z7345,Z2230,Z2230⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4869 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1650 88),Z6378,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2511 113),Z7490,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),(R (R Z5066 u42 42) u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R Z6868 u64 64),Z1851,Z1851⟩,⟨(R u56 Z2750 56),Z7716,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z380,Z4346,Z380,Z380⟩,⟨Z1329,Z5253,Z1329,Z1329⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z7188 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7831 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z559,Z4602,Z559,Z559⟩,⟨(R u29 Z1468 29),Z5599,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R (R Z7407 u16 16) u80 80),Z2273,Z2273⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z4925,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1754,(R (R Z6749 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z7521 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z275,Z4142,Z275,Z275⟩,⟨Z1167,(R (R Z5108 u42 42) u106 106),Z1167,Z1167⟩,⟨Z1870,(R (R Z6940 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u56 Z2841 56),(R Z7740 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z452 65),Z4397,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,Z5426,Z1359,Z1359⟩,⟨(R u103 Z2060 103),Z7249,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z585,Z4741,Z585,Z585⟩,⟨(R u93 Z1493 93),(R (R Z5673 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z4967,Z988,Z988⟩,⟨(R u103 Z1809 103),(R (R Z6790 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),Z7553,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z299,Z4198,Z299,Z299⟩,⟨(R u88 Z1229 88),Z5142,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1947,(R Z7030 u64 64),Z1947,Z1947⟩,⟨(R u113 Z2934 113),(R Z7767 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,Z4475,Z502,Z502⟩,⟨Z1402,Z5475,Z1402,Z1402⟩,⟨Z2198,(R (R Z7300 u16 16) u80 80),Z2198,Z2198⟩,Z3352⟩,⟨⟨(R Z614 u80 80),Z4771,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5768 u42 42) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,Z4833,Z722,Z722⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6313 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7476 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z176,(R (R Z4024 u42 42) u106 106),Z176,Z176⟩,⟨(R u93 Z1076 93),(R (R Z5014 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z6851,Z1836,Z1836⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7696 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4318,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),Z5225,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z7089,Z1975,Z1975⟩,⟨(R u60 Z3054 60),(R Z7802 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z542,Z4556,Z542,Z542⟩,⟨(R Z1434 u20 20),Z5546,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2237 u111 111),Z7372,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4906,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6538,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z7495,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨(R u88 Z1125 88),Z5089,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1855,Z6875,Z1855,Z1855⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7722 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u88 Z391 88),Z4370,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1336,(R (R Z5270 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2030,(R (R Z7196 u16 16) u80 80),Z2030,Z2030⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7841 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z563,(R (R Z4651 u42 42) u106 106),Z563,Z563⟩,⟨(R u29 Z1473 29),Z5611,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7412 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z927,Z4931,Z927,Z927⟩,⟨Z1761,Z6770,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z7530 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z284,Z4148,Z284,Z284⟩,⟨(R Z1172 u24 24),Z5118,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1905 109),Z6946,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7745,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z465,Z4404,Z465,Z465⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨Z2067,Z7265,Z2067,Z2067⟩,Z3320⟩,⟨⟨Z593,Z4751,Z593,Z593⟩,⟨(R u29 Z1501 29),(R (R Z5688 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4972 u42 42) u106 106),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1820,Z6809,Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z7558,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z4208,Z317,Z317⟩,⟨(R u88 Z1235 88),(R (R Z5158 u42 42) u106 106),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1951,(R (R Z7068 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u60 Z2950 60),Z7771,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4494,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1408,Z5494,Z1408,Z1408⟩,⟨Z2210,(R (R Z7304 u16 16) u80 80),Z2210,Z2210⟩,Z3375⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4779,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),(R (R Z5797 u42 42) u106 106),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2395 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),(R (R Z4842 u42 42) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6322 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2493 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z182,Z4032,Z182,Z182⟩,⟨Z1091,(R (R Z5036 u42 42) u106 106),Z1091,Z1091⟩,⟨Z1840,Z6857,Z1840,Z1840⟩,⟨(R u113 Z2720 113),(R Z7704 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z4333,Z354,Z354⟩,⟨Z1311,Z5230,Z1311,Z1311⟩,⟨(R u103 Z2007 103),Z7134,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 Z3061 60),Z7809,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z546,Z4567,Z546,Z546⟩,⟨(R u84 Z1444 84),(R (R Z5566 u42 42) u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2242,(R Z7387 u64 64),Z2242,Z2242⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z4910,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6578,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z7512,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z4100,Z255,Z255⟩,⟨(R u88 Z1133 88),Z5093,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1860,Z6911,Z1860,Z1860⟩,⟨(R (R Z2786 u120 120) u126 126),Z7730,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4384,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1347,(R (R Z5292 u42 42) u106 106),Z1347,Z1347⟩,⟨(R u56 Z2046 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u127 Z3244 127)⟩,⟨⟨Z568,(R (R Z4656 u42 42) u106 106),Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5632 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z954,Z4954,Z954,Z954⟩,⟨(R Z1786 u39 39),(R (R Z6782 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2556 113),Z7536,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,(R (R Z4162 u42 42) u106 106),Z291,Z291⟩,⟨(R u88 Z1181 88),Z5127,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1924,Z6953,Z1924,Z1924⟩,⟨Z2893,Z7749,Z2893,Z2893⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4441 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1380,Z5449,Z1380,Z1380⟩,⟨(R Z2082 u120 120),Z7272,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3326⟩,⟨⟨Z600,Z4756,Z600,Z600⟩,⟨(R u29 Z1505 29),(R (R Z5718 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4980,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1824,Z6834,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z7596 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4216,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5178,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z1960,(R (R Z7073 u16 16) u80 80),Z1960,Z1960⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7776,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z519,Z4517,Z519,Z519⟩,⟨Z1412,(R (R Z5514 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2214,Z7309,Z2214,Z2214⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4802,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z6026 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2456 u64 64),(R (R Z7462 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z695 u16 16),Z4814,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z6222,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7468 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z163,Z4011,Z163,Z163⟩,⟨(R u84 Z1035 84),Z4986,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1829,Z6842,Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z7611 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4226 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1266 29),Z5212,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1967,(R (R Z7079 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u60 Z3009 60),(R Z7786 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z530,(R (R Z4527 u42 42) u106 106),Z530,Z530⟩,⟨Z1419,Z5526,Z1419,Z1419⟩,⟨Z2224,Z7318,Z2224,Z2224⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4861 u42 42) u106 106),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u88 Z1641 88),(R (R Z6342 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2508 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4066,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1113,Z5061,Z1113,Z1113⟩,⟨Z1848,Z6863,Z1848,Z1848⟩,⟨(R u56 Z2746 56),Z7712,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4342 u42 42) u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨(R u103 Z2019 103),Z7164,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z3072 60),(R Z7822 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z555,(R (R Z4596 u42 42) u106 106),Z555,Z555⟩,⟨(R u84 Z1453 84),(R (R Z5591 u42 42) u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2259 60),(R (R Z7403 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),Z4922,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1737 u42 42),(R (R Z6733 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2527 49),Z7518,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z4134,Z267,Z267⟩,⟨Z1146,Z5103,Z1146,Z1146⟩,⟨Z1867,(R (R Z6936 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7735,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4394 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5422,Z1356,Z1356⟩,⟨(R Z2052 u39 39),Z7242,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z579,Z4738,Z579,Z579⟩,⟨(R u93 Z1489 93),(R (R Z5656 u42 42) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z967 84),Z4960,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1796 103),(R (R Z6787 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),Z7550,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z296,Z4171,Z296,Z296⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨Z1943,Z7009,Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R Z7758 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z496,Z4452,Z496,Z496⟩,⟨Z1389,Z5467,Z1389,Z1389⟩,⟨(R Z2133 u106 106),(R (R Z7296 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3337⟩,⟨⟨Z611,Z4763,Z611,Z611⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5738,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7450 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),Z4827,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2478,(R (R Z7472 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4021 u42 42) u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1057 29),(R (R Z5005 u42 42) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,Z6848,Z1833,Z1833⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7689,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4232,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z7084,Z1972,Z1972⟩,⟨(R u127 Z3043 127),Z7798,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z536,Z4534,Z536,Z536⟩,⟨(R u60 Z1426 60),Z5536,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2231,Z7354,Z2231,Z2231⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4883 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z6390,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z7491,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1119 u24 24),Z5067,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,Z6869,Z1852,Z1852⟩,⟨(R u62 Z2754 62),(R Z7717 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u88 Z382 88),Z4347,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7191 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7832 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z560,Z4603,Z560,Z560⟩,⟨(R u29 Z1469 29),(R (R Z5601 u42 42) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,(R (R Z7408 u16 16) u80 80),Z2275,Z2275⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z923 84),Z4926,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1757,Z6759,Z1757,Z1757⟩,⟨(R u49 Z2532 49),Z7522,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z4143,Z281,Z281⟩,⟨(R Z1169 u24 24),Z5109,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1871,(R (R Z6941 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u56 Z2843 56),Z7741,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z455,Z4399,Z455,Z455⟩,⟨Z1360,Z5432,Z1360,Z1360⟩,⟨(R u103 Z2061 103),Z7251,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3317⟩,⟨⟨(R Z587 u16 16),Z4742,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1494 93),Z5674,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4968,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1815,(R (R Z6791 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z7554,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z4200,Z300,Z300⟩,⟨(R u88 Z1230 88),Z5143,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1948,(R (R Z7053 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u113 Z2939 113),(R Z7768 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z507 u106 106),Z4478,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1404,Z5476,Z1404,Z1404⟩,⟨Z2199,(R (R Z7301 u16 16) u80 80),Z2199,Z2199⟩,Z3357⟩,⟨⟨Z615,Z4772,Z615,Z615⟩,⟨(R u93 Z1531 93),(R (R Z5769 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z7454 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,Z4838,Z724,Z724⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6314 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7477 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z177 84),Z4027,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1077 93),(R (R Z5022 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6853,Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7697,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4322,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,Z5226,Z1304,Z1304⟩,⟨Z1976,(R Z7094 u64 64),Z1976,Z1976⟩,⟨(R u60 Z3055 60),Z7805,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z543,(R (R Z4561 u42 42) u106 106),Z543,Z543⟩,⟨Z1440,(R (R Z5552 u42 42) u106 106),Z1440,Z1440⟩,⟨(R Z2238 u111 111),Z7374,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4907,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6542,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z7497,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,(R (R Z4094 u42 42) u106 106),Z247,Z247⟩,⟨Z1127,Z5090,Z1127,Z1127⟩,⟨Z1856,(R Z6880 u64 64),Z1856,Z1856⟩,⟨(R (R Z2782 u120 120) u126 126),Z7724,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z392,Z4374,Z392,Z392⟩,⟨Z1343,(R (R Z5278 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u56 Z2042 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7842 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4652 u42 42) u106 106),Z564,Z564⟩,⟨(R u29 Z1474 29),(R (R Z5618 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7413 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z4932,Z934,Z934⟩,⟨(R Z1762 u106 106),Z6771,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2552 113),Z7532,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z4151,Z287,Z287⟩,⟨(R Z1173 u24 24),(R (R Z5120 u42 42) u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1906 109),Z6948,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7746,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z470,Z4422,Z470,Z470⟩,⟨Z1370,Z5443,Z1370,Z1370⟩,⟨Z2069,Z7266,Z2069,Z2069⟩,Z3321⟩,⟨⟨Z594,Z4753,Z594,Z594⟩,⟨(R u29 Z1502 29),Z5693,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4973,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1821,Z6810,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4210,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5159,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1954,(R (R Z7069 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7773,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R Z511 u106 106),Z4513,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1409,Z5509,Z1409,Z1409⟩,⟨Z2211,(R (R Z7305 u16 16) u80 80),Z2211,Z2211⟩,Z3384⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4799,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5802,Z1553,Z1553⟩,⟨Z2435,(R (R Z7459 u16 16) u80 80),Z2435,Z2435⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4844,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6326 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4052,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1095,(R (R Z5037 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1843,Z6858,Z1843,Z1843⟩,⟨(R Z2731 u125 125),Z7705,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z357,Z4334,Z357,Z357⟩,⟨Z1315,Z5235,Z1315,Z1315⟩,⟨(R u103 Z2009 103),Z7149,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z3062 60),Z7815,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z547,Z4568,Z547,Z547⟩,⟨Z1445,(R (R Z5567 u42 42) u106 106),Z1445,Z1445⟩,⟨(R u60 Z2248 60),(R (R Z7398 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z900,Z4911,Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6626 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z7513,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z4123,Z261,Z261⟩,⟨(R u88 Z1134 88),(R (R Z5095 u42 42) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1861,(R (R Z6917 u16 16) u80 80),Z1861,Z1861⟩,⟨Z2787,(R Z7731 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z406,Z4386,Z406,Z406⟩,⟨Z1349,(R (R Z5293 u42 42) u106 106),Z1349,Z1349⟩,⟨(R u56 Z2047 56),Z7204,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 Z3246 127)⟩,⟨⟨Z569,Z4733,Z569,Z569⟩,⟨(R u93 Z1484 93),(R (R Z5633 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R (R Z7418 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z957 u20 20),Z4955,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1787 u39 39),(R (R Z6783 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2557 113),Z7537,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,(R (R Z4163 u42 42) u106 106),Z292,Z292⟩,⟨(R u88 Z1183 88),Z5129,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1930,Z6955,Z1930,Z1930⟩,⟨(R u49 Z2895 49),Z7751,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4442 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1381,Z5455,Z1381,Z1381⟩,⟨Z2083,Z7280,Z2083,Z2083⟩,Z3328⟩,⟨⟨Z601,Z4757,Z601,Z601⟩,⟨(R u29 Z1506 29),Z5719,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7446 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4981,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1825,(R Z6838 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z7597,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z4217,Z331,Z331⟩,⟨(R (R u88 Z1251 88) u120 120),Z5208,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1961,(R (R Z7074 u16 16) u80 80),Z1961,Z1961⟩,⟨(R (R Z2994 u124 124) u126 126),Z7777,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z522,Z4518,Z522,Z522⟩,⟨Z1413,Z5515,Z1413,Z1413⟩,⟨Z2217,Z7311,Z2217,Z2217⟩,Z3394⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4804,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),(R (R Z7463 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z714,(R (R Z4819 u42 42) u106 106),Z714,Z714⟩,⟨(R u93 Z1582 93),(R Z6290 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,(R (R Z7469 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z164 u20 20),Z4014,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1039 84),Z4991,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1830,Z6843,Z1830,Z1830⟩,⟨Z2628,(R Z7622 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4227 u42 42) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1267 29),Z5213,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1968,(R (R Z7080 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u127 Z3037 127),(R Z7795 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z531,(R (R Z4528 u42 42) u106 106),Z531,Z531⟩,⟨(R u60 Z1420 60),Z5527,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2225,(R Z7319 u64 64),Z2225,Z2225⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4862,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u88 Z1643 88),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2509 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z4068,Z189,Z189⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨Z1849,Z6864,Z1849,Z1849⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7713,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4343 u42 42) u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,Z5249,Z1323,Z1323⟩,⟨(R u103 Z2022 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7824,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z556,Z4599,Z556,Z556⟩,⟨(R u84 Z1456 84),Z5593,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u60 Z2261 60),(R (R Z7404 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z4923,Z908,Z908⟩,⟨Z1750,Z6745,Z1750,Z1750⟩,⟨(R u49 Z2529 49),Z7519,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z4135,Z269,Z269⟩,⟨Z1148,Z5104,Z1148,Z1148⟩,⟨Z1868,(R (R Z6937 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7736,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4395 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z5424 u42 42) u106 106),Z1357,Z1357⟩,⟨(R u103 Z2057 103),Z7243,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z580,Z4739,Z580,Z580⟩,⟨(R u93 Z1490 93),Z5658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z970 84),Z4961,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1798 103),(R (R Z6788 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),(R Z7551 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z297,Z4194,Z297,Z297⟩,⟨Z1200,Z5139,Z1200,Z1200⟩,⟨Z1945,Z7013,Z1945,Z1945⟩,⟨(R u113 Z2928 113),Z7760,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z497,Z4470,Z497,Z497⟩,⟨Z1396,Z5468,Z1396,Z1396⟩,⟨Z2189,(R (R Z7298 u16 16) u80 80),Z2189,Z2189⟩,Z3339⟩,⟨⟨(R Z612 u80 80),Z4769,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5754 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z4829,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6309 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2482 u111 111),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z172,(R (R Z4022 u42 42) u106 106),Z172,Z172⟩,⟨Z1065,Z5006,Z1065,Z1065⟩,⟨Z1834,Z6849,Z1834,Z1834⟩,⟨(R u84 Z2664 84),Z7690,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z343,Z4314,Z343,Z343⟩,⟨(R u93 Z1287 93),Z5223,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z7086,Z1973,Z1973⟩,⟨(R u127 Z3044 127),Z7800,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z539,Z4535,Z539,Z539⟩,⟨(R u60 Z1429 60),Z5537,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2235,(R Z7369 u64 64),Z2235,Z2235⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4884 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z7492,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1122 88),Z5068,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1853,Z6872,Z1853,Z1853⟩,⟨Z2770,Z7720,Z2770,Z2770⟩⟩,⟨⟨(R u88 Z385 88),Z4350,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1332,(R (R Z5261 u42 42) u106 106),Z1332,Z1332⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7192 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7834,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z561,Z4604,Z561,Z561⟩,⟨(R u29 Z1470 29),Z5603,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2277,(R (R Z7409 u16 16) u80 80),Z2277,Z2277⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z924 84),Z4928,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1759 u106 106),(R (R Z6764 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2549 113),Z7524,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z282,Z4146,Z282,Z282⟩,⟨(R Z1170 u24 24),Z5110,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1894 u39 39),(R (R Z6944 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2846 56),Z7742,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,Z4400,Z459,Z459⟩,⟨Z1362,Z5434,Z1362,Z1362⟩,⟨(R u103 Z2063 103),Z7259,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3318⟩,⟨⟨(R Z588 u16 16),(R (R Z4744 u42 42) u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5675,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2317 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1017 84),Z4969,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z7555,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z4202,Z308,Z308⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z5150 u42 42) u106 106),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1949,Z7054,Z1949,Z1949⟩,⟨Z2946,Z7769,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4486 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1406,(R (R Z5488 u42 42) u106 106),Z1406,Z1406⟩,⟨Z2203,(R (R Z7302 u16 16) u80 80),Z2203,Z2203⟩,Z3359⟩,⟨⟨(R Z616 u80 80),Z4775,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),Z5774,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),Z4839,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R (R Z6318 u16 16) u80 80),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z178,Z4028,Z178,Z178⟩,⟨(R u93 Z1082 93),Z5023,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z6855 u64 64),Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z7698,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4326,Z347,Z347⟩,⟨Z1307,(R (R Z5228 u42 42) u106 106),Z1307,Z1307⟩,⟨(R u103 Z2004 103),Z7120,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u60 Z3056 60),Z7806,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z544,(R (R Z4563 u42 42) u106 106),Z544,Z544⟩,⟨(R u84 Z1441 84),Z5553,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2240 u111 111),(R Z7376 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4908,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6546,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z7499,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z249,(R (R Z4095 u42 42) u106 106),Z249,Z249⟩,⟨Z1131,Z5091,Z1131,Z1131⟩,⟨Z1858,(R Z6882 u64 64),Z1858,Z1858⟩,⟨(R Z2783 u120 120),(R Z7726 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u88 Z395 88),Z4376,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1344,Z5279,Z1344,Z1344⟩,⟨(R u56 Z2044 56),(R (R Z7199 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7847 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z565,(R (R Z4654 u42 42) u106 106),Z565,Z565⟩,⟨(R u29 Z1475 29),Z5619,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7414 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z4952,Z936,Z936⟩,⟨(R Z1763 u106 106),Z6774,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2553 113),Z7533,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z288,Z4152,Z288,Z288⟩,⟨(R u88 Z1177 88),Z5121,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6950,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7747 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z471,Z4426,Z471,Z471⟩,⟨Z1374,Z5445,Z1374,Z1374⟩,⟨Z2071,Z7269,Z2071,Z2071⟩,Z3323⟩,⟨⟨Z595,Z4754,Z595,Z595⟩,⟨(R u29 Z1503 29),(R (R Z5710 u42 42) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1025 84),Z4974,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1822,(R Z6817 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z7587 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4212,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z5172 u42 42) u106 106),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1956,(R (R Z7071 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7774,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z512,Z4514,Z512,Z512⟩,⟨Z1410,Z5510,Z1410,Z1410⟩,⟨Z2212,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2212,Z2212⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5838 u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2440,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2440,Z2440⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z750,(R (R Z4852 u42 42) u106 106),Z750,Z750⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6330 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4054,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1101,Z5042,Z1101,Z1101⟩,⟨Z1845,Z6860,Z1845,Z1845⟩,⟨Z2734,Z7707,Z2734,Z2734⟩⟩,⟨⟨Z360,Z4335,Z360,Z360⟩,⟨Z1316,Z5236,Z1316,Z1316⟩,⟨(R u103 Z2010 103),Z7150,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z3066 60),Z7818,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z548,Z4572,Z548,Z548⟩,⟨(R u84 Z1447 84),Z5572,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2249,(R (R Z7400 u16 16) u80 80),Z2249,Z2249⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z904 u20 20),(R (R Z4914 u42 42) u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1712,Z6630,Z1712,Z1712⟩,⟨Z2522,Z7515,Z2522,Z2522⟩⟩,⟨⟨Z262,Z4124,Z262,Z262⟩,⟨(R u88 Z1135 88),Z5096,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1862,Z6927,Z1862,Z1862⟩,⟨(R u56 Z2791 56),(R Z7732 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4387,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5298,Z1353,Z1353⟩,⟨Z2048,Z7209,Z2048,Z2048⟩,(R u127 Z3255 127)⟩,⟨⟨Z573,Z4734,Z573,Z573⟩,⟨(R u93 Z1485 93),Z5638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),Z4956,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u39 39),(R (R Z6784 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),Z7546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z293,(R (R Z4164 u42 42) u106 106),Z293,Z293⟩,⟨(R u88 Z1184 88),(R (R Z5131 u42 42) u106 106),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1936,Z6957,Z1936,Z1936⟩,⟨(R u49 Z2908 49),(R Z7753 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z486,(R (R Z4443 u42 42) u106 106),Z486,Z486⟩,⟨Z1383,(R (R Z5457 u42 42) u106 106),Z1383,Z1383⟩,⟨(R u45 Z2095 45),(R Z7282 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3331⟩,⟨⟨Z605,Z4758,Z605,Z605⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5720,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2333 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3589⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4982,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1826,Z6839,Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z7604 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z4218,Z332,Z332⟩,⟨Z1254,Z5209,Z1254,Z1254⟩,⟨Z1962,(R (R Z7075 u16 16) u80 80),Z1962,Z1962⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7779,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z524,Z4519,Z524,Z524⟩,⟨Z1414,Z5516,Z1414,Z1414⟩,⟨Z2218,Z7313,Z2218,Z2218⟩,Z3395⟩,⟨⟨Z671,(R (R Z4806 u42 42) u106 106),Z671,Z671⟩,⟨(R u29 Z1565 29),Z6062,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7465 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z715,Z4821,Z715,Z715⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6294 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2473,(R (R Z7470 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z165 u20 20),Z4015,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1042,Z4997,Z1042,Z1042⟩,⟨Z1831,Z6845,Z1831,Z1831⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7624,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z340,(R (R Z4228 u42 42) u106 106),Z340,Z340⟩,⟨Z1278,(R (R Z5215 u42 42) u106 106),Z1278,Z1278⟩,⟨Z1969,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1969,Z1969⟩,⟨(R u127 Z3038 127),(R Z7796 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z533,Z4531,Z533,Z533⟩,⟨(R u60 Z1423 60),Z5533,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2229,Z7323,Z2229,Z2229⟩,Z3418⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z776 u111 111),Z4863,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u88 Z1647 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2510 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4069,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1116 u24 24),Z5064,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,Z6866,Z1850,Z1850⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7715,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4345,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R (R Z5251 u42 42) u106 106),Z1327,Z1327⟩,⟨(R (R u103 Z2024 103) u111 111),Z7182,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7830,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z557,Z4600,Z557,Z557⟩,⟨(R Z1462 u124 124),Z5598,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2262 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),Z4924,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1751,(R Z6747 u64 64),Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z7520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z4136,Z270,Z270⟩,⟨Z1160,Z5106,Z1160,Z1160⟩,⟨Z1869,(R (R Z6938 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7738,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4396 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R u103 Z2058 103),Z7248,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u127 Z3300 127)⟩,⟨⟨Z581,Z4740,Z581,Z581⟩,⟨(R u93 Z1491 93),(R (R Z5665 u42 42) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7436 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,Z4966,Z979,Z979⟩,⟨(R u103 Z1808 103),(R (R Z6789 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),Z7552,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z4195,Z298,Z298⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z5141 u42 42) u106 106),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1946,Z7028,Z1946,Z1946⟩,⟨(R u113 Z2933 113),(R Z7765 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,Z4472,Z499,Z499⟩,⟨Z1401,(R (R Z5474 u42 42) u106 106),Z1401,Z1401⟩,⟨Z2197,(R (R Z7299 u16 16) u80 80),Z2197,Z2197⟩,Z3351⟩,⟨⟨(R Z613 u80 80),Z4770,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z5755,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),(R (R Z4831 u42 42) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7474 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4023 u42 42) u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),Z5007,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z6850,Z1835,Z1835⟩,⟨(R u84 Z2670 84),Z7692,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u103 Z344 103),Z4315,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),Z5224,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z7088,Z1974,Z1974⟩,⟨(R Z3049 u124 124),Z7801,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z541,Z4536,Z541,Z541⟩,⟨(R u60 Z1432 60),(R (R Z5544 u42 42) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2236 u111 111),Z7370,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4904,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6534,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z7494,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4080,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1124 88),Z5088,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1854,(R Z6873 u64 64),Z1854,Z1854⟩,⟨Z2779,Z7721,Z2779,Z2779⟩⟩,⟨⟨(R u88 Z389 88),Z4352,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7195 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7840,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z562,(R (R Z4650 u42 42) u106 106),Z562,Z562⟩,⟨(R u29 Z1471 29),(R (R Z5610 u42 42) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2286,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2286,Z2286⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R Z4930 u42 42) u106 106),Z926,Z926⟩,⟨(R Z1760 u106 106),Z6766,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2550 113),Z7525,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,Z4147,Z283,Z283⟩,⟨(R Z1171 u24 24),Z5116,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2852 56),Z7743,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨Z1368,(R (R Z5436 u42 42) u106 106),Z1368,Z1368⟩,⟨(R u103 Z2065 103),(R Z7264 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3319⟩,⟨⟨(R Z590 u16 16),Z4746,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1500,(R (R Z5687 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3974,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4970,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1819,(R Z6805 u64 64),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z7556 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z4206,Z314,Z314⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5151,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1950,(R Z7067 u64 64),Z1950,Z1950⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7770,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4487 u42 42) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1407,(R (R Z5489 u42 42) u106 106),Z1407,Z1407⟩,⟨Z2209,(R (R Z7303 u16 16) u80 80),Z2209,Z2209⟩,Z3372⟩,⟨⟨(R Z617 u80 80),(R (R Z4777 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5796 u42 42) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4840,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6321 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4029,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),Z5024,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1839,Z6856,Z1839,Z1839⟩,⟨(R u113 Z2714 113),Z7702,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4327,Z353,Z353⟩,⟨Z1309,Z5229,Z1309,Z1309⟩,⟨(R u103 Z2006 103),(R Z7127 u64 64),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u60 Z3060 60),(R Z7807 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z545,(R (R Z4564 u42 42) u106 106),Z545,Z545⟩,⟨Z1442,Z5554,Z1442,Z1442⟩,⟨(R Z2241 u111 111),(R Z7382 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4909,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6574,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7500 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z251,(R (R Z4096 u42 42) u106 106),Z251,Z251⟩,⟨(R u88 Z1132 88),Z5092,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1859,(R Z6883 u64 64),Z1859,Z1859⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7729 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u88 Z398 88),Z4378,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1345,Z5280,Z1345,Z1345⟩,⟨Z2045,(R (R Z7200 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u127 Z3242 127),(R Z7852 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z567,(R (R Z4655 u42 42) u106 106),Z567,Z567⟩,⟨(R u29 Z1477 29),Z5620,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u124 124),(R (R Z7415 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,Z4953,Z953,Z953⟩,⟨Z1765,(R (R Z6780 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z7534,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z4155,Z290,Z290⟩,⟨(R u88 Z1180 88),Z5122,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6952,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7748,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z476,Z4434,Z476,Z476⟩,⟨Z1375,(R (R Z5447 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2074,(R Z7271 u64 64),Z2074,Z2074⟩,Z3325⟩,⟨⟨Z599,Z4755,Z599,Z599⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5712,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2329,(R (R Z7444 u16 16) u80 80),Z2329,Z2329⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4979,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1823,Z6831,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z7589,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z4215,Z328,Z328⟩,⟨(R u88 Z1241 88),(R (R Z5173 u42 42) u106 106),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1957,(R (R Z7072 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u60 Z2961 60),(R Z7775 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z518,Z4516,Z518,Z518⟩,⟨Z1411,Z5512,Z1411,Z1411⟩,⟨Z2213,Z7307,Z2213,Z2213⟩,Z3392⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4801,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2446,(R (R Z7461 u16 16) u80 80),Z2446,Z2446⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z4854,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6337 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z4056,Z185,Z185⟩,⟨Z1102,Z5058,Z1102,Z1102⟩,⟨Z1846,Z6861,Z1846,Z1846⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7709,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z366,Z4336,Z366,Z366⟩,⟨Z1317,Z5238,Z1317,Z1317⟩,⟨(R u103 Z2013 103),Z7155,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z3067 60),Z7820,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z550,(R (R Z4594 u42 42) u106 106),Z550,Z550⟩,⟨(R u84 Z1450 84),Z5587,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2250 60),(R (R Z7401 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z905 u20 20),Z4915,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1735,(R Z6670 u64 64),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z7516,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z4130,Z263,Z263⟩,⟨(R u88 Z1136 88),Z5097,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1865,(R (R Z6932 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u56 Z2794 56),Z7733,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4388,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z5418,Z1354,Z1354⟩,⟨(R u56 Z2049 56),Z7221,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z574,Z4736,Z574,Z574⟩,⟨(R u93 Z1486 93),Z5653,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),Z4957,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R (R Z6785 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2574,Z7547,Z2574,Z2574⟩⟩,⟨⟨Z294,Z4167,Z294,Z294⟩,⟨Z1186,Z5132,Z1186,Z1186⟩,⟨Z1937,(R Z6958 u64 64),Z1937,Z1937⟩,⟨(R u49 Z2913 49),Z7754,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z488,(R (R Z4444 u42 42) u106 106),Z488,Z488⟩,⟨Z1384,Z5458,Z1384,Z1384⟩,⟨(R u109 Z2121 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3333⟩,⟨⟨Z606,Z4759,Z606,Z606⟩,⟨(R u29 Z1508 29),(R (R Z5732 u42 42) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7448 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3591⟩⟩,⟨⟨⟨Z159,Z4002,Z159,Z159⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4984 u42 42) u106 106),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1827,Z6840,Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z7607,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4219,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1255 29),Z5210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R (R Z7076 u16 16) u80 80),Z1963,Z1963⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7781 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z525,(R (R Z4525 u42 42) u106 106),Z525,Z525⟩,⟨Z1416,Z5523,Z1416,Z1416⟩,⟨Z2219,Z7314,Z2219,Z2219⟩,Z3399⟩,⟨⟨(R Z692 u16 16),Z4808,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1567 29),Z6070,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7466 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30479 ok30479)
