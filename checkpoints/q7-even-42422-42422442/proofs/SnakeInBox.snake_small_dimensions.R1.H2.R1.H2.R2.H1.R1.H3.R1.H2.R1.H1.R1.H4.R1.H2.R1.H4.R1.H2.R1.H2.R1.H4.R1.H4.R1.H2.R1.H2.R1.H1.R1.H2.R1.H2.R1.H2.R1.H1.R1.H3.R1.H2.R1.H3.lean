import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 156136825323532) (lf 864791188308672547) (lf 156136825323532) (lf 156136825323532)) (node (lf 1614019) (lf 1008900880973791272) (lf 1614019) (lf 1614019)) (node (lf 1663131) (lf 107761266884616) (lf 1663131) (lf 1663131))) (node (node (lf 1122313) (lf 3539273) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 711647908646338576) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 918828887218683948) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990819) (lf 11812323342) (lf 1990819) (lf 1990819))) (node (node (lf 43433863553039) (lf 774698305241579536) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318457409680) (lf 7379409281792660979736) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 864791189248278582) (lf 114912724066449) (lf 114912724066449)) (node (lf 59930564993069) (lf 127556503011396) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108257235077) (lf 918823944785068062) (lf 117108257235077) (lf 117108257235077)) (node (lf 434217) (lf 774706000279437342) (lf 434217) (lf 434217)) (node (lf 135804250415303) (lf 13288824902) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913385) (lf 134154378674292) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597579) (lf 3490079) (lf 1597579) (lf 1597579)) (node (lf 8191210140077751713934) (lf 918839888039215168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 918834384642424872) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338135) (lf 8560036922513145774088) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432581) (lf 3408215) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292645) (lf 1008885487810969616) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443753096) (lf 7379517380278345973806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 1153003977911222292) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 954870333050617872) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 6420241640352802766872) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 7527172407557188288576) (lf 16309215443) (lf 16309215443)) (node (lf 7449927727) (lf 2097360) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836371463) (lf 105564055535656) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548443) (lf 7822194193255813709854) (lf 1548443) (lf 1548443)) (node (lf 5973401685) (lf 1044925283906158628) (lf 5973401685) (lf 5973401685)) (node (lf 17248919741) (lf 8707755023276515573828) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049378) (lf 918844280247222339) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023060679) (lf 123151745400872) (lf 127008023060679) (lf 127008023060679)) (node (lf 193520556818524) (lf 1153030365385375752) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 7379508356586416799760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 954858784151945262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638257831) (lf 17181098006) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559503) (lf 878301993096364056) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 7895990173451506008088) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 7822338331533634011208) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 135256305746036) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 878307491996762156) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 8264952079822667284510) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509781) (lf 140750642700356) (lf 123709622509781) (lf 123709622509781)) (node (lf 135255903944894) (lf 8707836089169320017990) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583015338118) (lf 123151745400899) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 8264952087519248678956) (lf 48933166948361) (lf 48933166948361)) (node (lf 843843) (lf 13959790604) (lf 843843) (lf 843843))) (node (node (lf 95117487743115) (lf 3539315) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221903) (lf 8265006115321614434320) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 7896071253637961613364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108541542600) (lf 130853024677926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 89620801191966) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 7822284261949826400280) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834291348) (lf 114358337101832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547829) (lf 1044949473900167206) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 1008901980485607470) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292335) (lf 7896125284738862252062) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 78074452492296) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 9076897090125446414440) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 900819985864613942) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 900815587817930792) (lf 1613893) (lf 1613893)) (node (lf 6510321741) (lf 127552476479496) (lf 6510321741) (lf 6510321741))) (node (node (lf 22541666230281) (lf 3490125) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772016811) (lf 7084261372214724771856) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 954857684640317484) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258181) (lf 118756785979406) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750407) (lf 819734300642795536) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 7895918115857467949080) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 7527172402059630149686) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13429720636300764741676) (lf 13960265798) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954846693886673028) (lf 954849988058832926) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 532505) (lf 864777994169024542) (lf 532505) (lf 532505)) (node (lf 135804116164759) (lf 14496784472) (lf 135804116164759) (lf 135804116164759)) (node (lf 974937) (lf 1062968271127281752) (lf 974937) (lf 974937)))) (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 105564055650368) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 918839882200645672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 972874285662797832) (lf 6376054815) (lf 6376054815))) (node (node (lf 684626317392527492) (lf 3359067) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739125925) (lf 774698305979777040) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996939) (lf 7896026214343152943150) (lf 5167996939) (lf 5167996939)) (node (lf 15369543845) (lf 135249863294996) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908614) (lf 1008885487811190800) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 7379472332187444281368) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 8265042170506912530496) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040911023) (lf 135254426697816) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 123156241842216) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 6715398556030482104350) (lf 1466539) (lf 1466539)) (node (lf 53332287348761) (lf 1044926381270302758) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753864720572) (lf 1044949475913433156) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 11074117765) (lf 3522863) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 6641611587432091074604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 141302345490649) (lf 1107999866670202888) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 7896017190651223769104) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 8265096203806836424750) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 91270471270436) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559497) (lf 900803493190197272) (lf 114910844559497) (lf 114910844559497)) (node (lf 7986405399) (lf 7527082313574408159256) (lf 7986405399) (lf 7986405399)) (node (lf 121510599237781) (lf 1008918473160114252) (lf 121510599237781) (lf 121510599237781)) (node (lf 16309182643) (lf 8560036937906308562980) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900690) (lf 918841537910636588) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548461) (lf 7822239229252087496734) (lf 1548461) (lf 1548461)) (node (lf 123709622509721) (lf 1044943973456347206) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248821441) (lf 1153040265150922822) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 5829855753602429288464) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460469257547055112) (lf 819749695416352812) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1925349) (lf 130851279847436) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 7822338300747308433424) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 7896107282434980642868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 13288996934) (lf 7449976939) (lf 7449976939))) (node (node (lf 3556941843) (lf 878296495940796446) (lf 3556941843) (lf 3556941843)) (node (lf 3691421721) (lf 7822320290746845429784) (lf 3691421721) (lf 3691421721)) (node (lf 65426915254295) (lf 96766419492876) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 972885283463430212) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507017) (lf 864790095440904244) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564847) (lf 1008893184392675358) (lf 1564847) (lf 1564847)) (node (lf 778315) (lf 7969660047360073564168) (lf 778315) (lf 778315)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1335429) (lf 1335429)) (node (lf 1288081174635470862) (lf 954863182198366262) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926090784102505085681668) (lf 963865983540641832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761933) (lf 17180983304) (lf 761933) (lf 761933))) (node (node (lf 79791760533807327459983364) (lf 3457359) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 7895918111459421437968) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 6715425586424339398702) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564549) (lf 17181032462) (lf 7852564549) (lf 7852564549))) (node (node (lf 81605370723237347941498886) (lf 864780748316999696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 810731499300388888) (lf 16308936883) (lf 16308936883)) (node (lf 1008921229187940496) (lf 918834384776822838) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676941) (lf 135253218738246) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 1008893184392585246) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 963857187447570462) (lf 1007677) (lf 1007677)) (node (lf 8191327264458147414166) (lf 15838961772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 860249) (lf 1071984266475061352) (lf 860249) (lf 860249)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 954870336271843392) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1008911876090232872) (lf 1630279) (lf 1630279)) (node (lf 15101321375) (lf 7969876220142187741192) (lf 15101321375) (lf 15101321375))) (node (node (lf 900803498022609030) (lf 3490139) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511117) (lf 6641611572038928285712) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772246155) (lf 864786791201767470) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 1153040261795479572) (lf 7047274535) (lf 7047274535))) (node (node (lf 1224988445433233416) (lf 89620398538776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103915996881045) (lf 8264916047727113371672) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 8265060184905422045248) (lf 64327135043605) (lf 64327135043605)) (node (lf 202317522370664) (lf 134155988795496) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 118208171548823) (lf 810742495423397932) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 53332287332425) (lf 891820486613844036) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001695) (lf 8707836088069808390212) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 112163272900684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 7895990184446622285868) (lf 1646665) (lf 1646665)) (node (lf 141302345474257) (lf 1153040260990173192) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1140957189) (lf 3285391) (lf 1140957189) (lf 1140957189)) (node (lf 11142328850567594852366) (lf 819734302253563920) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 112713566560397) (lf 7527091336166825705524) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 130852890460196) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248256136) (lf 89620398850072) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 135801968418983) (lf 7084369463003828371480) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 8265105231896812109908) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679221) (lf 8560262117887677497380) (lf 7852679221) (lf 7852679221))) (node (node (lf 1253401) (lf 810743601377476654) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 864777995108745246) (lf 4362592287) (lf 4362592287)) (node (lf 119311307448473) (lf 127557308735592) (lf 119311307448473) (lf 119311307448473)) (node (lf 3219847) (lf 140751985573976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 6641512492847125954576) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 7379562415175108132908) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925351) (lf 140749300662284) (lf 1925351) (lf 1925351))) (node (node (lf 918813498284261508) (lf 3416479) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 7896161305839299887120) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 7896125296833490157620) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 15839133804) (lf 15906726059) (lf 15906726059))) (node (node (lf 3556941829) (lf 819741998096760862) (lf 3556941829) (lf 3556941829)) (node (lf 532535) (lf 7896125281440327368728) (lf 532535) (lf 532535)) (node (lf 103366625961301253300994070) (lf 10067337238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 140750643134532) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118757524684948) (lf 900827139937992756) (lf 118757524684948) (lf 118757524684948)) (node (lf 141300197744817) (lf 783720896249823272) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810643) (lf 7231799291609604079624) (lf 1810643) (lf 1810643)) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 1008906378532118582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125907840344261) (lf 918833285130780712) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 1153011673687425032) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11068532865973856059428) (lf 864770297587630096) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7969930299079227113608) (lf 7822230230848925761582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 972891878251495438) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 918813493921603600) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 918817891967893528) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 963870381587415094) (lf 5704933395) (lf 5704933395)) (node (lf 1067481769849749676) (lf 15839395948) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650327059) (lf 98966985670696) (lf 30238650327059) (lf 30238650327059)) (node (lf 11585104751533025017898) (lf 7084324430306089467934) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798001593970114710) (lf 16509788278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985325) (lf 140753461706862) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 1008911876090232867) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 963880277192015912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 1153029265873731592) (lf 1843297) (lf 1843297))) (node (node (lf 9814001136676590682123) (lf 3408225) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 6936768500368374268044) (lf 783705505234534416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 7527172397661583638574) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 13959872534) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316511015053) (lf 810731500307120152) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098981675319574676) (lf 7379481339386699038744) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102762974726248130400518164) (lf 7896161332227578953792) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 135255768875116) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 878301994438541356) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 7527082316872943042590) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 1044942876092203076) (lf 5973385241) (lf 5973385241)) (node (lf 140753999085790) (lf 972891882009591878) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 127005338427527) (lf 117653516173347) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 7379508371979579588652) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214564942040) (lf 81373255860236) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3020005381) (lf 3457393) (lf 3020005381) (lf 3020005381)) (node (lf 131403519221931) (lf 7527136352371890192400) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 7379562419573154644020) (lf 114912724033677) (lf 114912724033677)) (node (lf 860201) (lf 108862791794726) (lf 860201) (lf 860201))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 8264961083723387158552) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8117540287063797563540) (lf 96767426232328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 972874287676063782) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910025) (lf 864786790463569966) (lf 1677910025) (lf 1677910025)) (node (lf 12953575607) (lf 7527172388865490616350) (lf 12953575607) (lf 12953575607)) (node (lf 977398781112287384) (lf 140751984877656) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326211) (lf 9076843038133824847960) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 7046766601) (lf 684626313432203280) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035271) (lf 7896071249239915102252) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 140751448145932) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401540) (lf 711647910458277904) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526737) (lf 6420178589958019465240) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920488879339945998) (lf 1008905279020580916) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1071986469458493610) (lf 2097328) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190675) (lf 864777994370547742) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362510377) (lf 1008889885857792024) (lf 4362510377) (lf 4362510377)) (node (lf 135804250415315) (lf 1441947) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 118761215885400) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 954862082686738484) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 918828887084204072) (lf 565315) (lf 565315)) (node (lf 1827019) (lf 1153003977105915912) (lf 1827019) (lf 1827019)) (lf 3490065))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 156136825651220) (lf 864791194952532022) (lf 156136825651220) (lf 156136825651220)) (node (lf 1630403) (lf 810743593928343592) (lf 1630403) (lf 1630403)) (node (lf 999920077649821850) (lf 108860778528776) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13745036271623) (lf 3375437) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611234443) (lf 6346391609265000529936) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 7822338316140471222316) (lf 119311039013061) (lf 119311039013061)) (node (lf 1597603) (lf 107761669537806) (lf 1597603) (lf 1597603))) (node (node (lf 25840603750411) (lf 783715955024183312) (lf 25840603750411) (lf 25840603750411)) (node (lf 864788446912544912) (lf 7526983234382605828120) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 7822284278442500816950) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315693645) (lf 130855037943876) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136316053) (lf 918821190502998046) (lf 117110136316053) (lf 117110136316053)) (node (lf 434201) (lf 783713199668396062) (lf 434201) (lf 434201)) (node (lf 119311441649815) (lf 13288562758) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 135253890302070) (lf 974965) (lf 974965)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 918839882200670272) (lf 303139) (lf 303139)) (node (lf 125907840311429) (lf 100060793061416) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510338127) (lf 882802293115224072) (lf 6510338127) (lf 6510338127))) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292621) (lf 6715389541134645952528) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 7527091332868290822190) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 11812372500) (lf 15906676901) (lf 15906676901))) (node (node (lf 711647915559436422) (lf 963849490866397200) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4094074917) (lf 6641602569237720039448) (lf 4094074917) (lf 4094074917)) (node (lf 14430134419) (lf 900825483825446976) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 127557845188696) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 105557613084712) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 7895981169550786134046) (lf 1564851) (lf 1564851)) (node (lf 48934106603545) (lf 1044925281758674980) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443613373) (lf 9002902928456405270596) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 109962102161480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118210990497927) (lf 963886874261880872) (lf 118210990497927) (lf 118210990497927)) (node (lf 193520556818520) (lf 972891877848842248) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 7527082309176361648144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601153036) (lf 963865983540903982) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577847527) (lf 8560027923010472411158) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316510998665) (lf 864780748853870616) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691405351) (lf 8264925054926368129048) (lf 3691405351) (lf 3691405351)) (node (lf 117112149942421) (lf 963880277192065096) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 17181868148) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 900814494413422636) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581245) (lf 7084369466302363254814) (lf 1581245) (lf 1581245)) (node (lf 119311441764553) (lf 114362497851462) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105569) (lf 8781623065464292442182) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981061849222) (lf 963886874261880899) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 7084369473998944649260) (lf 57729259970569) (lf 57729259970569)) (node (lf 942147) (lf 118756651761676) (lf 942147) (lf 942147))) (node (node (lf 112709673787531) (lf 3277173) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 7822320286348798918672) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 8265006135112823734324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 135251071254566) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161436819) (lf 107212987236382) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 7896071238244798824472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 972852294557827080) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 8560262118987189125158) (lf 16443416757) (lf 16443416757))) (node (node (lf 5972893717) (lf 819754091852234787) (lf 5972893717) (lf 5972893717)) (node (lf 12819292319) (lf 8265060166213724373022) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 81372987424776) (lf 761931) (lf 761931)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1106053) (lf 1106053)) (node (lf 34636696838159) (lf 918834384642531382) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 918829986595848232) (lf 46734412161093) (lf 46734412161093)) (node (lf 794717) (lf 130851011411976) (lf 794717) (lf 794717))) (node (node (lf 40134926016521) (lf 3539277) (lf 40134926016521) (lf 40134926016521)) (node (lf 15771984011) (lf 7526983229984559317008) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 963864884029276204) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258149) (lf 127552879132686) (lf 7047258149) (lf 7047258149))) (node (node (lf 43432789794823) (lf 819744752043212816) (lf 43432789794823) (lf 43432789794823)) (node (lf 7717969971) (lf 8264852997332330070040) (lf 7717969971) (lf 7717969971)) (node (lf 114912656949392) (lf 900819986267308086) (lf 114912656949392) (lf 114912656949392)) (node (lf 15906726093) (lf 118760544075846) (lf 15906726093) (lf 15906726093))) (node (node (lf 954862087250813074) (lf 963857187447791646) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 335897) (lf 900806791724859422) (lf 335897) (lf 335897)) (node (lf 135804653068487) (lf 14496522328) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597337) (lf 1071975470382039128) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 105558351306816) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 105558351282216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6375989279) (lf 1044931879700856840) (lf 6375989279) (lf 6375989279))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 7822194185559232315408) (lf 103915728511141) (lf 103915728511141)) (node (lf 7181295691) (lf 8264961095818015064110) (lf 7181295691) (lf 7181295691)) (node (lf 9003074085041038983332) (lf 7969885233938512265236) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 734173610880778264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 7527046284777389129752) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 918839882334961728) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407344877742) (lf 17181638744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 123151745310760) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 7084333437505344225310) (lf 1466523) (lf 1466523)) (node (lf 5973401673) (lf 118759068229720) (lf 5973401673) (lf 5973401673)) (node (lf 140753327849660) (lf 1062963874422947908) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 963880277192015939) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 6715398563727063498796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141302345490641) (lf 140751448113160) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1140957195) (lf 3359083) (lf 1140957195) (lf 1140957195)) (node (lf 61026049777679) (lf 7084369458605781860368) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 8265105211006091182126) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 11812503588) (lf 16577781927) (lf 16577781927))) (node (node (lf 792713258540826760) (lf 900827138058944536) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424633258023) (lf 810731501045317656) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 963886874261880910) (lf 134704738771141) (lf 134704738771141)) (node (lf 1108019665060905138) (lf 972874287541846052) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7896026202252887867526) (lf 94568939372588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 119311441666201) (lf 1098987168984891462) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 8707908146763358076998) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 684626310882066448) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098123534344) (lf 7822239236948668891180) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1990885) (lf 135249326424076) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 7896125277042280857616) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556295) (lf 8265042163909842763828) (lf 61028197556295) (lf 61028197556295)) (node (lf 109412288176133265261412394) (lf 1704112) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5704425491) (lf 783715955963707422) (lf 5704425491) (lf 5704425491)) (node (lf 450613) (lf 7896107267041817853976) (lf 450613) (lf 450613)) (node (lf 47834326425623) (lf 10403037198) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896983) (lf 1044942877501489220) (lf 7986896983) (lf 7986896983))) (node (node (lf 119307280490633) (lf 864790088998453300) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564831) (lf 7896161313535881281566) (lf 1564831) (lf 1564831)) (node (lf 680011) (lf 8559955857719852957704) (lf 680011) (lf 680011)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 963870381587324982) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 1008901980485435432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 774698303698042896) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 7084360467899201519662) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564517) (lf 882802293517877262) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365067) (lf 864770297789153296) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 819738698689347608) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7822338321638029361206) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 17181491270) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238650343447) (lf 94568939094056) (lf 30238650343447) (lf 30238650343447)) (node (lf 516139) (lf 1008893184392364062) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 15972917358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862825560) (lf 1108013063494090856) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 963875879145439267) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 918844280247222312) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827031) (lf 8560172030501967134728) (lf 1827031) (lf 1827031))) (node (node (lf 900803498022609028) (lf 3539291) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577741) (lf 6715398548333900709904) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053954476615417994) (lf 7822284274044454305838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927751) (lf 91269531746326) (lf 7449927751) (lf 7449927751))) (node (node (lf 149534722342924) (lf 878296495538143256) (lf 149534722342924) (lf 149534722342924)) (node (lf 134702322458773) (lf 6641611576436974796824) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 954868679756595264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 24696963180) (lf 135255500439656) (lf 24696963180) (lf 24696963180))) (node (node (lf 100615582834823) (lf 878300894926897196) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575925) (lf 6715425577628246376478) (lf 4362575925) (lf 4362575925)) (node (lf 6510288981) (lf 114362363895876) (lf 6510288981) (lf 6510288981)) (node (lf 17248936159) (lf 1153040265016705092) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 954875284275494988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8264925065921484406828) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345441489) (lf 8707908112678497615880) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020038157) (lf 3375473) (lf 3020038157) (lf 3020038157)) (node (lf 11142328850567594819598) (lf 7822239221555506102288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871693) (lf 819754093462863924) (lf 130305886871693) (lf 130305886871693)) (node (lf 860263) (lf 135250937036836) (lf 860263) (lf 860263))) (node (node (lf 936845489248239752) (lf 83568118751256) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968418967) (lf 7527091320773662916632) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 10402988040) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 9076843009546522525732) (lf 7852564533) (lf 7852564533))) (node (node (lf 13745439023113) (lf 819750793317302307) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 123709622395033) (lf 1044953871208480856) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227907) (lf 1062977069367787624) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 2751766537) (lf 6715299469142098378768) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147973) (lf 7527136367765052981292) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990887) (lf 7969876222341210996748) (lf 1990887) (lf 1990887))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 8265105194513416765456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879339946054) (lf 8265060178308352278580) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943819) (lf 15973351534) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704425477) (lf 878301993499017246) (lf 5704425477) (lf 5704425477)) (node (lf 3691323417) (lf 8265060162915189489688) (lf 3691323417) (lf 3691323417)) (node (lf 103367511432038939215151126) (lf 11007123492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 972886382975057990) (lf 16577880279) (lf 16577880279))) (node (node (lf 972861642219094152) (lf 918841538447507508) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304816) (lf 810742494416699432) (lf 106115624304816) (lf 106115624304816)) (node (lf 1810635) (lf 936831194992132104) (lf 1810635) (lf 1810635)) (lf 3375377)))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 1597575) (lf 1597575)) (node (lf 999886538786652302) (lf 900825483422752832) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 112713432342661) (lf 1008905279020367912) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810645) (lf 792724803009429512) (lf 1810645) (lf 1810645))) (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532857727317475340) (lf 900799095143464976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8560226109437932765320) (lf 7896017207143898185774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 140751448162318) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 96217938927759) (lf 96217938927759)) (node (lf 3557187621) (lf 83568118530072) (lf 3557187621) (lf 3557187621)) (node (lf 14430150867) (lf 1008906378532208694) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 15973613678) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 98960543219752) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 7379472335485979164702) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 2097307) (lf 1777753) (lf 1777753)) (node (lf 17248985309) (lf 936857587298123844) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 1008911880586788928) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1008916274136809512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348696) (lf 936857583271591944) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 7895990169053459496976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 7822338317239982850094) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 118757322850326) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059469) (lf 878300893584719896) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098977826827436180) (lf 7527055291976643887128) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307530437) (lf 8265096213702441074752) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 17181802604) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 864785690750451747) (lf 118208171532435) (lf 118208171532435)) (node (lf 499765) (lf 810734799580200990) (lf 499765) (lf 499765)) (node (lf 6510288969) (lf 1044942873944719428) (lf 6510288969) (lf 6510288969)) (node (lf 140753999085758) (lf 1044949476047650886) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 117653516173379) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166964745) (lf 7527082324569524437036) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153045214564942032) (lf 90169349013516) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5167489029) (lf 3482023) (lf 5167489029) (lf 5167489029)) (node (lf 105015240155303) (lf 864770298527350800) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629957) (lf 7527136372163099492404) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047028777) (lf 13960003622) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 7379562404179991855128) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406036) (lf 882790748243132424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662517) (lf 1044931881714122790) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346057) (lf 878307492130979886) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 8265042151815214858270) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627905540248) (lf 1071984265065775208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 1153049062452035672) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3375433) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 7822104113566684741648) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8265006130714777223212) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 9002983962463372509196) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 89619861667856) (lf 1171471) (lf 1171471)) (node (lf 106114751783057) (lf 6641539518842936737816) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322920488879339913230) (lf 8265105214304626065460) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941613) (lf 108864805060676) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362510361) (lf 7896161310237346398232) (lf 4362510361) (lf 4362510361)) (node (lf 119311441748119) (lf 1441915) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 127557308907624) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 963869282075697204) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 94563234840616) (lf 581699) (lf 581699)) (node (lf 1826971) (lf 90169080578056) (lf 1826971) (lf 1826971)) (lf 3522833))))) (node (node (node (node (node (lf 548871) (lf 3162391) (lf 548871) (lf 548871)) (node (lf 156136825651212) (lf 864791188510081078) (lf 156136825651212) (lf 156136825651212)) (node (lf 1663171) (lf 819750793317302312) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 13959757832) (lf 1810525) (lf 1810525))) (node (node (lf 22541129293831) (lf 3391821) (lf 22541129293831) (lf 22541129293831)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 7896125292435443646508) (lf 128107132035269) (lf 128107132035269)) (node (lf 8929278100447367282850) (lf 108861181181966) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789794827) (lf 810737552788455440) (lf 43432789794827) (lf 43432789794827)) (node (lf 105564995960976) (lf 711652309242986520) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085524113) (lf 7896071254737473241142) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315693613) (lf 135253084520516) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136283269) (lf 918841536971112478) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362412057) (lf 810734797835272222) (lf 4362412057) (lf 4362412057)) (node (lf 135804250415255) (lf 1704091) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 17181573296) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 125908377182341) (lf 1008906378532012072) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510338079) (lf 891809492369981448) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370117) (lf 3473751) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 7084324422609508073488) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 819750794927980590) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 118757188632596) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 963877532305375248) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3557072917) (lf 6715389545532692463640) (lf 3557072917) (lf 3557072917)) (node (lf 8929188018558074372242) (lf 7822320312737077985344) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503516619794991923246) (lf 130856380121176) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546404981246148614) (lf 107215269134376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 8264916051025648255006) (lf 1564843) (lf 1564843)) (node (lf 53332287348809) (lf 972868787232243750) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753864851676) (lf 1153030369411907652) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682161262724) (lf 109964249645128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044231) (lf 1008922871206674472) (lf 127008023044231) (lf 127008023044231)) (node (lf 193520556802136) (lf 1044949471886901256) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 810727102998806544) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1008901980485697582) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 8560036930209727168534) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697043081) (lf 864774695835664408) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228309031) (lf 6715425574329711493144) (lf 4228309031) (lf 4228309031)) (node (lf 121510599237829) (lf 954875276826361932) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880275) (lf 17181884534) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 900814488306475052) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058221) (lf 7379517371482252951582) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764505) (lf 972886379418288198) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105537) (lf 9002983994349209714758) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 1008922871206674499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 7379517379178834346028) (lf 57730333745161) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835723) (lf 3252619) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971431) (lf 8265042144118633463824) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 7527172400960118521908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638249672) (lf 17181229094) (lf 15638249672) (lf 15638249672))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362526773) (lf 8265006119719660945432) (lf 4362526773) (lf 4362526773)) (node (lf 65426915254343) (lf 1044920334828765192) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 9076843010646034153510) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5972893705) (lf 819754099167117364) (lf 5972893705) (lf 5972893705)) (node (lf 1564855) (lf 954849988058923038) (lf 1564855) (lf 1564855)) (node (lf 1007709) (lf 7305577260705321746440) (lf 1007709) (lf 1007709)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 1288081172555022350) (lf 100066497511478) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 55531042086981) (lf 95662746484776) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 134149546344456) (lf 6241820749) (lf 6241820749))) (node (node (lf 40134926082057) (lf 3359055) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 711647911196475408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1008900880974069804) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 130851414065166) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863536647) (lf 878301992559493136) (lf 43433863536647) (lf 43433863536647)) (node (lf 12282405043) (lf 774702701744554008) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734800) (lf 7822320307239519846454) (lf 123159329734800) (lf 123159329734800)) (node (lf 15906726061) (lf 127556637229126) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230218758660702340) (lf 963877533244899358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516157) (lf 918821190502776862) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 15570526312) (lf 135804116066455) (lf 135804116066455)) (node (lf 958569) (lf 140751985311832) (lf 958569) (lf 958569)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 107215269249088) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 954868679756480552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321431) (lf 7305793433487435923464) (lf 15101321431) (lf 15101321431))) (node (node (lf 900799099506311300) (lf 3440987) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 7895981161854204739600) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 7379562416274619760686) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 8560181044298291658772) (lf 7449944167) (lf 7449944167))) (node (node (lf 1187857) (lf 711652308504789016) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 774702704026288152) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 7822338327135587500096) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449976937) (lf 129757942218856) (lf 7449976937) (lf 7449976937))) (node (node (lf 87421443301511) (lf 123158389325864) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 7822203200455068467230) (lf 1400987) (lf 1400987)) (node (lf 48934106505241) (lf 127555161251944) (lf 48934106505241) (lf 48934106505241)) (node (lf 134156258083004) (lf 140751448604740) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 7084333445201925619756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961617) (lf 8560262102494514708488) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3020005387) (lf 3195245) (lf 3020005387) (lf 3020005387)) (node (lf 11142328850567594852390) (lf 7379517363785671557136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724082829) (lf 7084369478396991160372) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 13959987236) (lf 15503777959) (lf 15503777959))) (node (node (lf 936828446616682632) (lf 918817891968114712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 7896017195049270280216) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 1008922871206674510) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 140749300858916) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900678) (lf 954870334929666092) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592311) (lf 7379562407478526738462) (lf 4362592311) (lf 4362592311)) (node (lf 123709622493385) (lf 140750776918086) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 1153049061244076102) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 2751782921) (lf 6346364587667236257808) (lf 2751782921) (lf 2751782921)) (node (lf 12101532535098123517960) (lf 7896026213243641315372) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1876163) (lf 17181016076) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 8265060158517142978576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 43435743043599) (lf 918833285265195060) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 14496956504) (lf 16040960235) (lf 16040960235))) (node (node (lf 3556974613) (lf 810734798842003486) (lf 3556974613) (lf 3556974613)) (node (lf 4362526761) (lf 918817892102406168) (lf 4362526761) (lf 4362526761)) (node (lf 65426780905495) (lf 10403086356) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 1062957276011003972) (lf 7986896951) (lf 7986896951))) (node (node (lf 84122707067016) (lf 878307492533633076) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 8265096195010743402526) (lf 1581121) (lf 1581121)) (node (lf 12765696389844770111562) (lf 1153002877594271752) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3358987)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 963877534855512118) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 819754091852234792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305037) (lf 7969732104954111623176) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 810727101253877776) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 7527082325669036064814) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 1044931880103510030) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387275) (lf 878307490117713936) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 864774695634141208) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 7896125297933001785398) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 14497218648) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 95668450738216) (lf 47830836387863) (lf 47830836387863)) (node (lf 1007679) (lf 6641602572536254922782) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 16375570548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007731) (lf 140753059053672) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687899719) (lf 109956397858856) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967038111) (lf 8707745983091911983112) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 7084333429808762830864) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 11812388886) (lf 7449927719) (lf 7449927719))) (node (node (lf 149534722342920) (lf 783715955561054232) (lf 149534722342920) (lf 149534722342920)) (node (lf 846776247694688404) (lf 6715398552731947221016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 102762089264516544363790356) (lf 963875879145553984) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 24696963176) (lf 17181769832) (lf 24696963176) (lf 24696963176))) (node (node (lf 118207768879239) (lf 819749701120606252) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575917) (lf 7084360459103108497438) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332377) (lf 972885282054144068) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248936127) (lf 8707908145663846449220) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 1008918473160097859) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 6715425585324827770924) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191888) (lf 9076842994153359736840) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167521805) (lf 3408241) (lf 5167521805) (lf 5167521805)) (node (lf 97318524510375) (lf 7896026197850478526480) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 7822239241346715402292) (lf 121510062301381) (lf 121510062301381)) (node (lf 860261) (lf 17181212708) (lf 860261) (lf 860261))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 819738700300075032) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 738675560167014408) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 1153049058962374692) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 864786790262095907) (lf 1677910037) (lf 1677910037)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905638600) (lf 1062968267570511960) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260675) (lf 8707908156658962727000) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 7046766629) (lf 7084234350616960499728) (lf 7046766629) (lf 7046766629)) (node (lf 110514274869385) (lf 864785691690139692) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892547) (lf 1153029266142167052) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401546) (lf 878285499884830736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959233624260750) (lf 711652306692849688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423038629232654) (lf 954862082686828596) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943787) (lf 16376004724) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704687637) (lf 864777994168983582) (lf 5704687637) (lf 5704687637)) (node (lf 450601) (lf 954846689524039704) (lf 450601) (lf 450601)) (node (lf 103367511432038939215052822) (lf 11141341222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 1044943977013116998) (lf 16577880247) (lf 16577880247))) (node (node (lf 118757524684936) (lf 98966985883700) (lf 118757524684936) (lf 118757524684936)) (node (lf 140750441922748) (lf 819749693805658152) (lf 140750441922748) (lf 140750441922748)) (node (lf 1810587) (lf 7969669054559328321544) (lf 1810587) (lf 1810587)) (lf 3408145)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 999903581552459926) (lf 900827140743299136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 864791188308672552) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810637) (lf 936839991085285384) (lf 1810637) (lf 1810637))) (node (node (lf 110510650499207) (lf 3539285) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856059404) (lf 954842291477217296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262138234951729288) (lf 8264952088618760306734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 82473304375316) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 79170072240144) (lf 96217938911371) (lf 96217938911371)) (node (lf 3557187605) (lf 963853888912687128) (lf 3557187605) (lf 3557187605)) (node (lf 16309199059) (lf 8265096208204882935862) (lf 16309199059) (lf 16309199059)) (node (lf 7449960495) (lf 16376266868) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832446984211) (lf 100060054863912) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 7527046288075924013086) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 2097275) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248985277) (lf 7969885260326791331908) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 1008911876090257472) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 1008918473160097832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 7969885227341442498568) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 6715425569931664982032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153092) (lf 7896125293534955274286) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577798375) (lf 127553416003606) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 819744752580083736) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857884217955877012) (lf 783709903281045528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 8265105220901695832128) (lf 134704738771155) (lf 134704738771155)) (node (lf 111830139851395719213236274) (lf 135255903092846) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782145171) (lf 864785697394393132) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 7822230222052832739358) (lf 499757) (lf 499757)) (node (lf 6510288921) (lf 1098986069473263684) (lf 6510288921) (lf 6510288921)) (node (lf 140753998954686) (lf 1062963874557165638) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 117660831105102) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 810742496161595436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153045214564909264) (lf 91268860657676) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 5167751181) (lf 3506545) (lf 5167751181) (lf 5167751181)) (node (lf 97318524477583) (lf 7822284257551779889168) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 864790089736650804) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108541542600) (lf 118758396592166) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161191059) (lf 1008895936929988632) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161174) (lf 7527136356769936703512) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9002984002601856041108) (lf 891797947497889800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 140749300875302) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972893719) (lf 963865983540813870) (lf 5972893719) (lf 5972893719)) (node (lf 12953575583) (lf 918821190637289502) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627771322520) (lf 1071984262918291560) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3449251) (lf 9076897081329353392216) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 7895891089861657165840) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 900814488709169196) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925283) (lf 1153040261258608652) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 774698303698001936) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751766673) (lf 6715326495137909162008) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644899552838074382) (lf 7379562420672666271798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742797) (lf 13960249412) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136283283) (lf 900806791725080606) (lf 117110136283283) (lf 117110136283283)) (node (lf 532533) (lf 8265096191712208519192) (lf 532533) (lf 532533)) (node (lf 122610110881991) (lf 13154607172) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805189939383) (lf 129756332163180) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 954857684640038952) (lf 614467) (lf 614467)) (node (lf 1728715) (lf 91268592222216) (lf 1728715) (lf 1728715)) (lf 3522835))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 1279072875734794252) (lf 878307492667850806) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1728707) (lf 864786790262095912) (lf 1728707) (lf 1728707)) (node (lf 6510321749) (lf 118756383326216) (lf 6510321749) (lf 6510321749))) (node (node (lf 40133315338247) (lf 3457357) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745452171) (lf 6715326490739862650896) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 8265060173910305767468) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315726437) (lf 13959806990) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863536651) (lf 878300893047848976) (lf 43433863536651) (lf 43433863536651)) (node (lf 105564995944592) (lf 7822131139562495524888) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159329734856) (lf 8265006136212335362102) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315497005) (lf 17181474884) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 89620801503262) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 532521) (lf 819741997224230942) (lf 532521) (lf 532521)) (node (lf 135804116164807) (lf 1704059) (lf 135804116164807) (lf 135804116164807)) (node (lf 974953) (lf 1044953872617767000) (lf 974953) (lf 974953)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 105558351282211) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 900825483422728232) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376054863) (lf 114361021562888) (lf 6376054863) (lf 6376054863))) (node (node (lf 110511187435657) (lf 3539287) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 7527046280379342618640) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 7822239238048180518958) (lf 7181279307) (lf 7181279307)) (node (lf 16443547813) (lf 127553281785876) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908618) (lf 1008895936393117712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7852171301) (lf 7084324427007554584600) (lf 7852171301) (lf 7852171301)) (node (lf 1744981) (lf 7896107289032050409536) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 134154915053656) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 13086867496) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 6641611579735509680158) (lf 1564827) (lf 1564827)) (node (lf 6510288983) (lf 1044926383417786406) (lf 6510288983) (lf 6510288983)) (node (lf 140753864851644) (lf 972891881875374148) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 954873077803057219) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 1008923970718318632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123710025179345) (lf 1071971069651173384) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 7822230214356251344912) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124504285601103884) (lf 7896161322331974303790) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911015) (lf 9076770944255903072278) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559501) (lf 878307490654584856) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691307031) (lf 7084360455804573614104) (lf 3691307031) (lf 3691307031)) (node (lf 134705007239381) (lf 963882476215320652) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880243) (lf 7969741127546529169444) (lf 16577880243) (lf 16577880243))) (node (node (lf 7895918115861830975622) (lf 918828887084392492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548469) (lf 7527091324072197799966) (lf 1548469) (lf 1548469)) (node (lf 123709622509769) (lf 1044943975603830854) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 9076770970644182138950) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 2751782949) (lf 1008923970718318659) (lf 2751782949) (lf 2751782949)) (node (lf 12101532535098123534404) (lf 7527091331768779194412) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3309943) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 918813494055895056) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 900818886755680308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638233288) (lf 13154779204) (lf 15638233288) (lf 15638233288))) (node (node (lf 1220629) (lf 774706001822973982) (lf 1220629) (lf 1220629)) (node (lf 3691421737) (lf 900803493592891416) (lf 3691421737) (lf 3691421737)) (node (lf 48934106488855) (lf 10403020812) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 891820490170613828) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84122774184073) (lf 864790088797028387) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226783) (lf 963857187447881758) (lf 12819226783) (lf 12819226783)) (node (lf 778323) (lf 936830095480487944) (lf 778323) (lf 778323)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 1288081174635470870) (lf 100060793167926) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115943860034904130) (lf 954858784151683112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761941) (lf 135249057988616) (lf 761941) (lf 761941))) (node (node (lf 79790579942186610048679940) (lf 3440975) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 7822131135164449013776) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 7896161321232462676012) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 135249460641806) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863667727) (lf 864770297587589136) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 783709901133512728) (lf 12148170899) (lf 12148170899)) (node (lf 123159329702032) (lf 8265042165009354391606) (lf 123159329702032) (lf 123159329702032)) (node (lf 130307900154029) (lf 134153707094086) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087250813060) (lf 1008895937332641822) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 499755) (lf 954849988058611742) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 15570264168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958553) (lf 1062977067220303976) (lf 958553) (lf 958553)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 954868679756505152) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 963875879145439272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843423) (lf 936856483759947784) (lf 1843423) (lf 1843423))) (node (node (lf 900803497552822404) (lf 3473755) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304007577765) (lf 8264916043329066860560) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 7527136368864564609070) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 8560262109091584475156) (lf 7047274567) (lf 7047274567))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 7895981166252251250712) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317522370664) (lf 130857453863016) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 100615985504407) (lf 810742494416699427) (lf 100615985504407) (lf 100615985504407)) (node (lf 855787295240175770) (lf 7895990176750040891422) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973401625) (lf 891820488761327684) (lf 5973401625) (lf 5973401625)) (node (lf 17249001711) (lf 8560262135479863541828) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 112161125417036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 7379481350381815316524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 141302345474265) (lf 8707836055084459556872) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5167489035) (lf 3244399) (lf 5167489035) (lf 5167489035)) (node (lf 11142328842320922066958) (lf 7527091316375616405520) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871749) (lf 7379517383576880857140) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 936845489248256140) (lf 918841536568459288) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730988573316399126) (lf 8264952076524132401176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 1008923970718318670) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679253) (lf 7969885242734605287460) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551422750854) (lf 1008900880973979692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 7527136360068471586846) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493337) (lf 118761215451224) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 1044953874765250648) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 7046766631) (lf 6420151563962208682000) (lf 7046766631) (lf 7046766631)) (node (lf 114912455614661) (lf 8264961094718503436332) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876131) (lf 1044931879969292300) (lf 1876131) (lf 1876131))) (node (node (lf 774698310208405636) (lf 3219847) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 963849490866487312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556239) (lf 7822338320538517733428) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 15570698344) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704458261) (lf 819744752982736926) (lf 5704458261) (lf 5704458261)) (node (lf 4362526745) (lf 7822338305145354944536) (lf 4362526745) (lf 4362526745)) (node (lf 103367511432038939215151174) (lf 10403102742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1071964475265761348) (lf 7986667575) (lf 7986667575))) (node (node (lf 972861642219094152) (lf 900818886352986164) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028284) (lf 8265105202209998159902) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827037) (lf 82472499068936) (lf 1827037) (lf 1827037)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 122606218043535) (lf 1008906383028650038) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 864790088797028392) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843421) (lf 8560027915313891016712) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068316684945203691532) (lf 819734300642836496) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443769540) (lf 810743595673223214) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 140749300678670) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 900827137522073616) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 900803493189976088) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 954863182198456374) (lf 7718215763) (lf 7718215763)) (node (lf 15906480301) (lf 15570960488) (lf 15906480301) (lf 15906480301))) (node (node (lf 47832447000599) (lf 107214061027368) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 6715389548831227346974) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 16510050422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007723) (lf 140753327489132) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834057990151) (lf 954873077803057192) (lf 47834057990151) (lf 47834057990151)) (node (lf 1826975) (lf 9076680864566774104072) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 7527055287578597376016) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 8265006131814288850990) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 108861718052886) (lf 7986798663) (lf 7986798663))) (node (node (lf 149534722326536) (lf 810737553325326360) (lf 149534722326536) (lf 149534722326536)) (node (lf 1098981675319574692) (lf 7084333434206809341976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102762974726248130400632852) (lf 1008911876090347584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 24696946792) (lf 130857722298476) (lf 24696946792) (lf 24696946792))) (node (node (lf 118209782161559) (lf 819749694678155308) (lf 118209782161559) (lf 118209782161559)) (node (lf 532541) (lf 7379508364282998194206) (lf 532541) (lf 532541)) (node (lf 48933972287513) (lf 972885279906660420) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577847487) (lf 1153049061109858372) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 116553870327875) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 7084360466799689891884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1013431976714764496) (lf 1153049057083326472) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217707533) (lf 3441009) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 7379562399781945344016) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 8264961099116549947444) (lf 130306155323589) (lf 130306155323589)) (node (lf 860233) (lf 11812519974) (lf 860233) (lf 860233))) (node (node (lf 10109185075051545919507) (lf 954870333587488792) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 135801968320663) (lf 7896026202248525037592) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 747682759421771784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724904574675183108148) (lf 114361021808678) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 48929945346069) (lf 864786796906020910) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228243487) (lf 8265006123018195828766) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905638552) (lf 1098997064589541464) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 9003056061838852423768) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 7526956208386795044880) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013063) (lf 7822284272944942678060) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892515) (lf 1153030365653811212) (lf 1892515) (lf 1892515))) (node (node (lf 918828891447050372) (lf 734173610343907344) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751783085) (lf 6346391613663047041048) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920480632667160590) (lf 963869282075787316) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15772246187) (lf 16510222454) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 864780749256523806) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 450585) (lf 963853888912998424) (lf 450585) (lf 450585)) (node (lf 119311441748167) (lf 11141079078) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 140750777352262) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757524668552) (lf 98961281540148) (lf 118757524668552) (lf 118757524668552)) (node (lf 1153027620231151792) (lf 864785690750451752) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827027) (lf 8559964864919107715080) (lf 1827027) (lf 1827027)) (lf 3457297)))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 1335435) (lf 1335435)) (node (lf 999903581552459918) (lf 918839882200645667) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 900819985864507432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865973856010252) (lf 963849490866176016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769480) (lf 7084369475098456277038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 936831195797438484) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 107212048023568) (lf 96217938911367) (lf 96217938911367)) (node (lf 29140480991253) (lf 1008889885857480728) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 8265105215404137693238) (lf 14295916691) (lf 14295916691)) (node (lf 7449927759) (lf 16510484598) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650327047) (lf 105557411561507) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548459) (lf 774706002561171486) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 747687708499165220) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248919773) (lf 8560181070686570725444) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 1008913531800387648) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 117653516173352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457348696) (lf 8560181037701221892104) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 7084360451406527102992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249052438445024641036) (lf 8265060175009817395246) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638257863) (lf 135249997512726) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 819738699561877528) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675319459988) (lf 7822203197156533583896) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311307530389) (lf 918844280381472840) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 17181818990) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 864785690951942188) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 7896017198347805163550) (lf 12953559221) (lf 12953559221)) (node (lf 5973286937) (lf 1107993268728021060) (lf 5973286937) (lf 5973286937)) (node (lf 140753462083774) (lf 8560262136579375169606) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981531652258) (lf 123156241842254) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745221) (lf 7822230229749414133804) (lf 57730333745221) (lf 57730333745221)) (node (lf 1153045214430691536) (lf 11812306956) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 7896071233846752313360) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 7822284277342989189172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638249700) (lf 127554489745446) (lf 15638249700) (lf 15638249700))) (node (node (lf 12013723795) (lf 1008889885857701912) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 864774696573861912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 114359612276744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 7969885243834116915238) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677893641) (lf 1008901984982138926) (lf 1677893641) (lf 1677893641)) (node (lf 1581247) (lf 7822338308443889827870) (lf 1581247) (lf 1581247)) (node (lf 778333) (lf 140753058881640) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 1153051262549065832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181033515) (lf 8264825971336519286800) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125705) (lf 7896107278036934131756) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 82472901722126) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 774708755769425936) (lf 43432789811215) (lf 43432789811215)) (node (lf 105564995961004) (lf 7084261376612771282968) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 7527136373262611120182) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315742765) (lf 118760409858116) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516071190661) (lf 900827138461597726) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557105689) (lf 8265105198911463276568) (lf 3557105689) (lf 3557105689)) (node (lf 122610110881943) (lf 13154345028) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 130855843790958) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 156134677839884) (lf 1008905279020490804) (lf 156134677839884) (lf 156134677839884)) (node (lf 680003) (lf 963864884028997672) (lf 680003) (lf 680003)) (node (lf 1728667) (lf 11812274184) (lf 1728667) (lf 1728667)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p31526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef20e6c1df03ca3a920e4c1cd002e072288cc3792225445e88b827904e63b3a88bce0904ea37ea88ac3d10c4a42b2889c38b070e2d1a888d1111d4a075475d511183c6077474e510f82b2061a886c6130b9a195a885c6590922196a884c39b0f861efa883c4ff0c2a13a241dc8db107520fe432883ea20b09f416842478d52091a881c5430c05440605d80ee843f0e841cd8631043d43fe3178656a1fb0f841ac50fb82b2071a119c223006a0a5411950f9817604827bfc73f0ecd3df67be8f7f0e5a3dea814c1f92052180a32fc125050602ec160465d8cbe17bc32e48558732219442a50f78c62195a87ac0bb01e143ce28e874aa12f02ec0914f819f023dea73fd0971cfd43c61158283004d436e02e90daa1df0f6c1f950ed8d7210ee1fd843a9fbb1e343c88fdc90530fec034843c846f1a4c11b87571052238e46888e2a1d70c341d750e98c1e14ca873c04f0311439611486c70d09438e0b0857b0a4943860498827904e437e47787e6a1bb14ec30150db87f610ec049887190e223b43f24e0d9c1a1e047074f8385021caa44dc8eb11353e067c087811f054366200848b008a10b286bc6850e8a180a86ac4890db9434e35d86de91d3188c31d47dd8fba23a2868c3f90825433e4768870a19b3b2c777826b1dad432e1118232a19329f453981a314d1431e35d86dca18b365c6c487851b190a9615283ae8e831d0430150c3864a1a2c01c8234a1831d8c3d450bf82b2062285ec4a50c1212fa85dc1b10c6a088207cc63707d61efa07ac0f5001a03e2809c3e3202542b6856863ea173186420b84e0a16f18cc3bd87bca16b0f540c9820ea1670f5c0878210a1631d7c3ac8684a15f1904856c3ef215722fc4608860843b07e410e50a187be18bc3e387bd0d860f0c30b87ab0dda062a263c62f2141130626085e3098d42863e3909d87be1efa84dc5732133413440e418f8c3a1eaa0c5c7a90f561cfc34f86848167062c007818e816302cc00580b09f27013c21447d18fce1f3e00487d10f9d3b6637984b29d6702fc26680f2889f01ec201858d0d92113a73fcf870f123e4a132c3e90f8104a634d8426810b1a74370405580b2016c02e805700aa02147428eb71dd23b6416e90a91e1a0994365812884cb42a4786822904ca0d5c094c7871e21021e3458232810b04b402c805b00ae015420180851ade39fc7598eb505ba1b34094844f20be18d41f1821c810b016c02b8055010a3bac7438edb05ba42a482f8f1706ae1e1c78f4085810a020c043812d00b6015c02a909921361b34842909d215642a48508e8aa13b1b3484282dd213a42863c88e88a10b100c842509988063b5c3669098a13b08a436682dd1d1611e484e90a0a157417c36684030252070c227509da13a098a2a8c3e50f7515062a085510c0542a611486c104c1429e34c86dea14b0c541d750a38c321392850c40308f21afc226509f861a0d6a84ec1b7162d426e02a844921363b72224c4030891426e02a90891dbe100c84e844f0d92426a84ec05521123b7c2c6909b8f0a3b8a84cd08920fa113c77784770b1a425e77687851ded4256200822700a2009a849c51b0c05421e2399086a1230a0415c480191de2002847c6a900a210aa436c8b510d942364778826a1171cfc3bf44498b0611dc224508988f2421e35f907ca10b160c23b844c905b0134199818c8fb71f6c41640c783fa031a841c2db05aa0eba840c0c3024541fe2018448a0fb100c225507b8d9a0bb2838c40320e11f8e41186410fc6230a834c6250c56323240cd069103141e627a90778fbe207a83ac6a30e3141ce13286c70d961f02838c6cd089541be3658262a0db13fc32b506b8c46182c27a8641111b2234834c8f3116d419e0bd8181004d419630c8558a0c7100c227506188061b34227505f84521b34132505d8c2a13fc270505b8a36157a82cc83720af23cc446480391a2200a82ac61509c1414e4778868a0a31b34131504f916e227e479889e91231fe445c47df8fbe224241cc8f1107141363ee88a2a09721b445a882aa09318742735047878240d2822c1f903fa048a821c4cb0c05410614082eca07f1af436e4f318f1a1e3c79146e79e461e2479946e58dca199c3734f279e4e1e44798503d830a10842b0503b8e6623663ef88d8a0730ea417a5037845608b41d7503585020afa819c4af0c0540c61e487170f5940be36c8734a05b09ac769480f90b61fe6478880e8fc31f843fc502b823e087a814c1610439409e20284070c0540962d085150a6d408e28a8572a04303b411c82c0a03f0c3480d501d81fe18ac801501b85020f141d750198bbe3ff280bc3c5060a0afa80ac18303ed404e0fc81af0439404634c86dca01f1a94216482f91da20ba805c10f201540360648132a0171c8c74648c5860a3a02093c127002a04a2431c7e310c521263f188488f9b1f344628664908b236c422484191e62102804c159004d401e0fc821ea00b146c2ad500387a20fbc108900190b23ffe4798818904323044104ffd8bc613e27fdc3bf07e53fe61e282ba9fef0f3c7fac3b707de034c4308205102b1f8440a4ff381a608147f8c1331fdf203c47887f49fdb188c3204feb8cf219c40fc821d036206bc3bf4fe98c160edc1014fe78c4a0f441074fe58e461cd2322c4ad09bd190e32285df0c853f8e37c83ad0c05) (ReplayFast.packedGroup 6 0x91480f8242a37f1aa412251bd808a121c05651bb855a090a8dcd08d06d608d28b5c07122d5464e25a850aa2bb011424680ac89d30b8409244e389c617cc27448eb905e23ac347801d232523ae35c8069105e4574127454985d223aa29fc5490a7d46de40b8204a36b20ec1cc51b38c7e1fb445c51b1861a0cd28d7c6cb04c146b618a90f2a3570a2434240bd817a0a328d4c6bb229d469e34b90d2a34b0b141478300a3470f941d751a18c2e1e928cfc6c520c546762de85a714f9466e1f591998c6e401a8cbc61509bd464e1a081caa2e705f40b247d38d221052088c7d3022145be022869b0855201e03780ae9003200440351698d36431a3f8c06f01591f4e3f887d2a27344e421e51378c3244b62ac91198bfa1382881c637043542862fc865691db01bc47645558aaa403a839c07120fd237e03888dea07b12bc063502b8fae20ca5b5c5a70b7a2daa7f9c6af08753cc689b868e9e4f1a5c36e48f38d4210aa478c631200d23b616f88eb8d8e0982470c6cd0899237e35f844c846f409c8814223844608da46dc3bd1fe5104e1fc841291471acc45148cb80d245a2464c22920e5231e7988f26918310048c9473f88021cfa45fc3fb225922d6034916e91670fb488c40878446021a457d0a1098d22b630c903c846b088c11a440f87f2103a208c3f90821094e1128252849b0894126443d87f610f2127c225049d21961f3902a88730fec21c443f87f610fa0abc86502ad212e432884a90472194411481790ca205a3fdc8650ff5224e46088be911323044494857918222223ecc8570fb11fae42b87ea8faf22d43eb4877916a21da405c8b51015221e46d888690ff236c43f47f791b61fda43ec8eb10f922ae47888aa8fdb23c43f647d591e21f52442c8f111091bae47986ea8ffb23cc3fe40b991e602e23e5c8ed0f951cf6470873c9157237c39e46eb91961baa332c8c90cc922a646386648bdb22cc2f64851915a17b2427c8af0bd91ff645485ec8fdb22ac2f6439990a20e623eac84f0731055e3fe815681731fb405c40098faa00223e9c7d300111f2e3e580088faf1f5c00447d98fb200228a0c6c5088d018e0319172a24b1704892468f80d2450219fc403067d091e113824684671a3c11950e3880e438a876c06921d944263179108a17707e485d4ed9880a3b62859c62b2165430e13a90c29f2710047c9444980f61122094c4010251421603d9084a32b1b04042416583f60592146c22b05190986114826084bf08a412f44b3880a12ca122c2270489090611382408487089c121425d84520972214c401085110be200842e889b100c2264317845a0c5a292c4070a49086e0fc821a844307e4110421983f20862215c4010855109e200842686af01e41ab48e58d9223928afc07522bd42de1f290b6a0bf01f482f508f8802423a818c61d2061464e26c842aa3230ea41d2835aa31f0ba4132518d8a36163a161c1a7004d0af615e839f0585462e23a907c916301c483148538bda0e6442988b0a313061c00e80eea30f01c48c2c6c520f90d8623f84030b020d8226ec6a109b9407e1f0901ea307057c0e548539182214a41ac857106944a625784e4882700dc06b8412a0df0114245912886af08a41ab906ea2431b2489051818a6644ee45c889991e22262881c7410c060584292506180fa41822a9c553220510561fc841484a308941285127878e0eba451c22522e60b2c89d48698bda228c47588ac8b1721a404a45878b16161a477c07b224d14fe29f860291cb100c03d858d0899112e2018071089523363f388ef1199233e47288cea2ff007409541eb83d60104057513d8d3644f28bec62f0cb545ee22886e4a27b153489e484d91e621341cc50d58d3643528bcc6710dbd455635e9154a2ef125437251698ace45a28bac72b0cf21dfa8b9c6b309e210ea8b8c6790e5545a61fd826d0d7245a48b7c347228145b60f58041015545ae20186bf0902112a828c22920a115860f380ae8abb15742f88560885b10042165169a26e10f28b3c6df22cb19a43955155a2aa1dfa88ec6c1091a4472402c8ed10091376200804b09b9458e3a383aea24f1afc201847d224d458628f8602a2bf0b74854515d858a049289bd13710ed137626e842a8b0f161c301515b8c661efa8acc743075d0d561a88355075d455e35f84732239122624486e4a2ab19ac36f51538d2e1b7a04cc6ed0e31025e1f483ae8003025c0008098a2a30fe40188414a29f1bb4395513d880244f28a6c6bd0dbd452e34b9142a2931fe440d50df85120eba434d0df10d1451e018852ca27b013c89e51458d32450e36086dea283089435c825084c708a4131513f87d618dc3de513d891210b289dc877226e093a158c3eb0c6e0872151c2b105460eba89cd05310e544de45a8832a26b17e426f457f8afe15ec301452d87f21a4429684148b2f1e841d745958b2a17dc2cb507180fa41c2899c5c52263146c2c9473f8e7e1a94342512f8d4a152c86c500f8802403a896c6b70ada10f2895c0950fd322d43f4512983d201b405743618d9201c4226435f86be0e8c1b050c38446430a3f8c8e50fe1449e2c1844c91a3002c0e344478806111a404c8d110110cfe03b844a86770cfc1ce833aa24b184c3168656a0a301f48285123836218d42c951218b02111a88fc485223b1a6c36e511b87ca)) (q (ReplayFast.packedGroup 6 0x36e26d3c27904da369a9b6c27504f235526d0cd6504e636829b5c1b703e10ade35182b7048535d69b6936b229635d29b5c26726d54db66c6827526d735cc6bc936980864d8a9a7c1fb03fa4d3a9b3cd7504d636329b2c6c30e554d8e15792bca6c3050482249c381a6270a413c82721854d0e3529342a6bf115c21d535d808e03ba9adc1fb03fa08a403e8026a1c31a5401e90e121954d661708126a6af174c2e48446a6ab002c0955353876e182c88a51e580fa47929a8c3a70bf61efa660c16f198112e625c87fc9ab7356c6b248cb88b6232a9a7c66d0cde009a9a6cd811af94d2e24986e4a6931b04793534389064d0a9a3c6bd0f8145e634b8dafa2f21c626aec451230a356c232846308ba36ba6adcd5d08aa356a6d9cd5f08c636ca83dc3ad074e07f40fc812b20f60cfa6dac7e7011d36be6da93311b5d4d1624184d72687152c2135341809e443a99fc05d08794cde37690e4a3c31a8499b48bfa3c222fa99ec6710e314cee11c82b8a6731a84241933789ae10aa999c05d04e64cca99ac26d2667079404a51f18d2e47c2997d32f04654cc623b91849b03360422a8d8ca65f20ac3f48000a65b194c283532b8c4a4baa994c1950419430630d83c721814c9e366807d24294c9606e8204a647182406e820524964c5a990c6a10d3e155a98fc6f30c054c763059262838306ec0e08026a63716542cc851b0bb94c6628d85c30ab14c5e30492a8a62b1d6c3b08684a6270f8c31a81c304394c4633986670ecd4c3e25084990d7e418a986c60b25d14c2e1f181af04314c2631a81b104354c1e27a93058fbe2292981c63503620872980c3e3037e086297fc60b25d24bf6448863ea5f7188c97cc60b25d24bde4488640a5eb03fc10892f39032190a978c64302664bbe3fd88c2a5db17f42fc8592a5d7084414fc8190c7d0a6e14f838f05354ba61de80d304094b9e28784e2a5cb3ea472284571f754b8e37784b2a5c314542d1853685e718cc3de42ef85e60e9417752df8a2a1ff2964c77b2591333e1be8371199d4b768c882eca5b70f943bf52d987d21efa96bc6170c5e1f0c32d52d58c5a172432b52b98c2e4ae2969c62d0cb14b46365825ea5170f0c1ef87c507ed05962918164898f1f1c1e186170f524a2c26383c30f9248d2967c3c30f554b361df83f4a59701d412e52c9836e0d72963c62f0cb14b1636c8f94a5870f7c960c7c507e94afe3e287a8a57b1a8c121524d87ae1c8c31584a5021e493295dc10f10930b4442484f8a55b0f6c95652b98f921eaa8bec7c722f94ade41082d0a56b1a8c12048219042211a927c613249d4ace26185e90c754ac642082d0a55f181c2d9863aa4bf0f0c3e2925ea55b0bec7fd52ab84fa0a72954c4a509854a9e28a85a10ae54a9631787c0a1fb095487e52a38142054a950c3d907e54a7e2819244a53b01b405652858c2e0f2431787c307ca1eac3de87bf0e1a4a1294dc5030c2a195a070c0e701c14a6614082f907d20bc2070c0e1004d4a5e1868338a52b1f7c27c52938bf21392948c61725154a3e30b87a8a51b129425e528b8c5e4a263e18658a50f1b1c12f52858d86062a941c7c30cb94a0628f8164a4ff205c44e44c78b92131c1ef862f0f7a1b0c845527d8db21cda92ec3c105ee497293dc51b0b2149e631685c90cb149de25284f8a4eb4284272527383060ce2938c075004d49be07582bea4db18c4809526b8786497a929c3e724a549a62d38642a4cf1b2422352658c56068c21990790425493692684f8a4c705b4101526187be0fd292fc2fb24bb0f6c1fb525b8a7a180a2bac4330ae9493e316924ea4b3492c25f52578772183406e925582ea081a929c11b11e149462e786130cb1493e2e08658a49b41dc109484990922252925c88710254926364844aa48f1a9c12052458966180a921c4090979490602788f2a47f0f647fd523d83221da41ae523b8a0a1b9291cc7df09e948de03d907ea46b0f641fa5233826648c63fb881ea45f016c22d86b9012a21c421e522d94f229bc0878a68a4571a7446fc0430485120624088dea01301cc80452298d72093a893c767061a449a416c54f105945fe039917f039d000604a80550001210e42182d0a44f0b444228398a44b18bc3de522380ee46122c5c6bb010914b601881e50b1614b23e9c5310fa5488642485ec8a9301d42a451718ce645c290fc049048548763548051048548163549204a437209c11a52198e860c5a90bc69d21a5485635480512381484e450856ea423012c214520f8d520144217520d8dea0a32905c6790cd21d9a904c58308e22382903c04d06664762902c0510859480e2be85770c0515362a68f92a4031a6c24288c08aab013c2aa48c1809623028f3c69b23cd47f619391fca3ff1a5486851ed8d7e47b28fec693046947ee34e86dea3f312b437c51f7861a0d728fac6bf067d47ce35a824ea3e3123c37151ef891e1b928f6c479067d47ae0a08124a3d301e48e151e788e610aa8f2c6cd04c1478e34e9142a3c321c404851df8fde037a8eec0430159476e01d832504690196032834704a147663538244a3af0c341f0835ca3ab199c12151d3878a40d28e8c0eb09c540160c19004a39f06ac0b251cd835243c28e5c04300de470a8e4c69d0485471e2fb86568fb721bc3ed8234a38b14bc20a51c38d821a748e0c26304c2) (ReplayFast.packedGroup 6 0x99c6fd5479a8f209bc1368e08a8f33b7c13c8dfca8ef04b41825467878a01b4a3380a8a8eb09d476454678472519aa39c71b0f7d50961e283af284a05fc878547185e20bac3638f8b80de098a7c4cf8b1f0e1cb47c4546f80820cea9efc3e927bd51b61f3901aa047168c811546b83860d72a34d3b51881519e0208334a8cb1dec3e0538f878a4e3c19a54638a1e3a1a9efc7290e4e4f7aa19c6fb05394e7e9da80ff24654e16a04830d273e498ca31830d078e0b8c9c283b7070e30046228b9328664e0a171c3e103f206bc9ba83af05c6440aa31d01f076e07e41c38b93188e18a480180ff18814e7e9cf9408a8c3501c26d539f861a498ca2f9403076e0fbc42c8fff070e4e7c609545f87ca4fee18681af26ea0d7436593faa8bb1e6c8139314a8b7409c0c554598ec60cf2a2bc6cb275151563b193ac91930fac31b88c8a8a718dc1f5939b0265514606a8ff0a89f0b043cc833aa89b03f4801544b874a0b02a24c60f1fed511e1db84daa88b1da49d454438be21642a20c3d1276950fe36b8736a87b0a1c1d7543b836a110c2ca543988161302a1bc5f10bfa139aa1ac22f067550ce1e89406a86308b49f052938bde4a4aa17cd79203d50b614283ae858706b4161542b80d602b2a14c85b07dd509e1f5919981f64662a12c3c5075e0cd411c90f0a84710cc27a5421824e3a029cfcb93273e311a94ec1f7253a07c2a0fc3d7042150760fd830f2035506e2e581f4a7db047c9f6539f81fa0f5c9cf53fba6ea06bc9fd8260a83320ec409541781f6440a87ac23921e9505680380bb2789504e03c8260a82318dc809540fa00e03049e2540d910e4aa2a05c38906e22d62a04c38706e23092a03c80f07dd400680083eea80b0e1c1c48b1ea8070f3c1e88bb0a8030e1c60053ff87122d0a74bc3031d2d4ff625793c4a7f701d488148c9919201d48cc53f997621c8c5f451658cce45929fbc3af050a1caa9fac37117954fce1d4839f075a46aa9f8cb7f03462c2a9f7c3a9073e0cda9f6c11d004d4fae10e90290395347e5ac8d1f032a2f2a9f4c3110e954f9e19b833927cb013412153e389ce120c27253e1861e009a9efc3c5203640dc1888684a56f42cc1eb92b6a74b1de49d253dd895a12bc14653db87d21de43ba91aaa7b33c5c766826b1db546ae81b91ab075d4f5e02491c8a7ab01d413153d384963b5a9e8c311075d4f3e33586670efd4f369c7833ca797304c62090b317254f1e9e38cc501fe2ec29e4c4db18794f1e07e810117d14f1610e900700e604929e1c01d03954f062868f20a77f01ac8814f5d84963d729decdff27763b5a458c4a11162125a9ddc06f04b94ee61818ef8a76f030414653b581fe18ac10853b3a27e4d9407c53b18b8649ea9d7c23905794eb620b85d10ab94eae38d93a98c6e0fac3e053a78e521a129d2c7750d094e8e1c38c1aa7430a148fc539f8c5208429cec3d104214e6e07d9006a7331c9c8fc539790c60fba9cac3e3075d46ee02491baa727068c314820ea7231c6c166538f87520b029bdc32b05814de615e82c105020c1299ac857107949961ea9264a3c34e349c7507ba3c241ea97ac62325e94c8e1de9322a667016c99a532f88b64cca6d9c035265d35766ae8db2a6bf0f749bd53298c424de2194c69306514b2602e935ea4c70f9496451c58c524ca25b5c3bb24c50006015800089d305042744797807647123cac5bb16d51bae3cb86ea8e7b1e5439e48ab8f2a22aa961c3bd264947fe01e91fea45301a4914520987864b0a8a3c461228d448603d92089fbb100c89048658f0e3f72197c1f910c9056e197815aa6b7100c9ad52b987864ae28b7c48d22dd238603e88e0848f0144123538f8c6e03e489f90130d861dfa9c6c3dd26054e2e3048640a64b184499253898c62173c32c53878c160eec2de863f11224c729c2c3c703061d8c19c511b8c5e446a9c1c60f25d1136e30884daa70318849bfc60b0c7d426e84d820ea46308449188134a6fb18a40ca820ea6f70bf41fb53798b3a408a9bbc4a50c1a17b29bac1af07c60d62938c2ed05e202ec93848c587be0fac5e683e9195a049c56b80fd11894dbe06a8d20a6db1c5c0c744db81aa0812267c4cf09b6180a9b0c6270a2a4c1e983857082b7056c90c5345807a1a5420a51e180ee4d828edcd67025e35aa194c3290469469e3509344a29b002c83e514b851e021a825c56d1a31228e34a88a28fa71a5401e87d2948707ec0fe8a43148a009a451c03d20951f6e03488a28fa71f4c19487daa19700f434a90ca932f07ec0fe8995132e009a825d0d12096432a895cdd103be44ac4154dd18d2a476a6d7c17502de29c2402c825100a06926d3c68921a136863bd85989b3f11bc8f04d758d8a1caa120c2411af1357e13c8dac856f012415b42419b22090434b914d0bf60e9c8d342419b2235d41208da126da3592120cd750d464d8c157804d0482354c1d083ab06721e6413c8dde9aab35d430085f526de35543519363055e012402884e11b5e357c6abcda71aca09bc6ab4d5fa6de35546ba8d9f1abe09e46e84d9f8d46450a6aacd751aaa367c9b6914b1ac9367e6ba8d55229636826aacd9f1aaa099c6ab51a7a34e1f029b8d14d0f814dbe9b891ef26dd4dce36382df229d4dc66ba8d52a6df09e46c64d9f84e609b46cf4da184f236826dccdc708ae))) (q (q (ReplayFast.packedGroup 6 0x179497454af879e30c218ec0d3077a4ba40ff85e5063946d61f194ae863b0c9418e91b5052d0e5e1dc8396a64b4aaca0c9324a5830f741e192c0aa0b1bec383818f197d33ce37d8707031e33caa81c3bd0ff220e43ea81ff2a030c7c14b502b80d240ac91454ffa1663232a7ec37d18f546260239188a41b0b8418142e785ce48321cbc80d1026213441d839706360a5aa7dc0f9227e3fac9b2417182d205c43ec53cb9ffe4f2aa7cc6a305a553de18983aea9eb1a7412254f387260a5aa72c2d523210b4e0218244859f0b4c1c982cea817533c2fe90b8a80b0e041c58b4ea7270eec307817504054e161ea9392a43f069c18b51cd8ff2080a1b6c051237d0d9e1b38cd706f2341a1b3c36706da338a3bec15b075d012615f82bb009247621fbc01f002203c216bc5f909c1020e9c293d3270a04b48e68083078e0fdc18683e1243e48fc1fa94050c3a20543b1879905ae07ec30084e7243a439c19a42d7861a187440a8763078e0f8490f903721be0ebc84182d706b6519ca73800f001653943be81c7200e17e427284e70836143aa02c3c701060fdc1f0812d239a0c3490f940aa70b04b48e68083078e0fdc18683e1243e48248e69384a43f501407781fd243d5016024804706690fde1fb940506e550f62bf8eeca70b04b49c2943d29e30c1c72f540ba39a04b4a5894be87ef502c1e380830f8a0fdaa5fc50d1cc150f60698c7aa817502c8e69209270a31ec5eb8d0701a652fa90fd43d243d53be1da8298a74f1c9c9d354ed876a0a72a75c76f254d53a60058188902b0f1c40a87aca9cf42fca6254e5878e004c98a935d8672013419b521fa6ba487a079c015001603caa71c021002603baa70c3c70ec6536e30d87aca033406409943f7a3360f9ca6d83f6a9bf10840c29064a9bb186427385fd0abd536e17080f8a3f737ec8fd9478a9b353140218334a97f52fc69b54d78d3a1a6419d52318c5603fc91854d5832e064c5f754d38cf219c43bf50198fe6236c82b9018a9a3170c28d94cf882e4192a66d2d90f7618cca65c6cb0efd5326115822905d9531e31987c0a98b0cd49ca8242a987146c2e194c18c32105c2ab54bf81fe48cca5d41bf837e06e401354bda97201e417554bb87aa4ed2a5cc2f105d61b1c13154b78c32424aa5ac00b024952c606980d5190d4836060920c9aa316e46a8548b8c3a063c3859496a9130644a0b54358ff24ba29ffc5230c054f9e1da83eea72309249c8521fa72a487c19a5395866a1a9c19c47fb8ff604da87cc30d272935a613e94ac8b4718a42d1948894731c8c6464815866e1a8c9f34399a7ba0eba041c3c7010647340968a3927fe0c0ca5883bd01a609f4a1a948b061235a43d686fb053a20f441d881525d2179487c83cf073135a613e80d3077a04b4302861d1fee03d46b490f8a96328e4a5853ff947232dc9c293fea967506414e54a780e60712a1ac3bd101a20dc0ff9435052d522e1de8337067208bc0b394a703fd50d60b39434a89318d411050f986120c3442683d31a0d28e609691cd07be0fce1df830107e517ae3139057113e13e42f58572810748243a68763296252cc04193ff289243e2041c3bd063228e451e8cb716ca34ec13e9371101a522c04154b3a70a32dc3b18d3b0c1e522c46d54b1a39a31ec9c2946b87122cc287cc38916f914e687c800b220104c6186946a8173183c0b785b90a7102263bf93a88107034c1de860f02de4e0c2dc881310221fdc41d889b02620a7414b8537005e02240418705046a17ac28c882501721f2aa57c63503860882a56c723256d51ce1eb8fff10820844168861f28e552ae9e38132a9531dbc28a85a1034615ca931c30d24c51f463e88094a94f506414b4e21a76e0eba709ce1304ea3882a52c637204d4d1e35d9346a9470404099549d8ede523e28a909b8c52426a7f7cfef026d4dc6307949ca39b48249e991cd24124e14618937128ef0dd4683523187aa48c29b8cc31078a0c341f0901f0bea090437d87ad0ec21b646c69371291e1b7a8e6d1cd241251daa50c60f076e52760b78202a85f096417a51cda39a50bca4e940ba4120dcea058c3116ca0dcc683549f80d601bc175549da39a50bca02d3852809526e2868eeaa80b48249decd0706ea30c287ec1b321f947369de91cd270a5012a4cc3a9065a0aeaa4bd13f01f218dc361945aa77b48249de93d3a80a30c41c58b64a77b48249de83e3025a4e1465b8bd701fa50829ded3bd270a502a9decc31196e341c9de93d2a92b1f1492e549382de4b82a48c3c50ec21c4c3d3548f8d7a0d6a9b8c6c126e1523606a8200a917040469b54898a2a426aa43c0ff0269521637d903a9abf357c6ac548188aa38eaa33c30d06b14efe03693bea84b02246a94ef3843a01cc8034ed79dae3a041658ef2807f00fc05453b18efe1ec49d853718dbe0f14a4050d3a1a64dc28e6d425078a0fcc65b8a3f025a30c46bc93bd061a0ebc8e6835d0d96098403a93011d0203f45eb51cda77a0c3403c82610d823bbc13a82791d9637fc11c91cd28cd4ef6124825f277a1b0413c8eeea84b0f141f98cb7078a0fcc51f812d18624f4c6bc8ed71a0e09b418683591bfe01b4a3381a92849520e79a8e110dca124c790548184761a6419b547f8dbe434c35e87baa8fb1b5c39a547b8a4a180a6fdcdfb04e609b47644dfb9bfa) (ReplayFast.packedGroup 6 0x3f4a84556587a24df2a0fc0fd283d558e23885daaac301ec226555f802a002c07751a3a3461902aaec62525ed556e45c86409ec309dc1348f6085170a2c37c4c43988630dc2ce8c38988716c42d28c42aa37546c2144e319f5e38c271ec3b7215d38c67188e3d1c9955662fe85f30ab5555e1de8202aaab0f1c3d65553862243caaa8c4bb1cc143d61e282bb21ea0afa877c3bf21dd45ce06083ae861f003c187817d2989147e28f91728ebb0c443ae554f88c63e9a87cc1f921f155361db82049f5f55347d784571f7d38f622a8e3caa9b11742318f9caa9718243038d2ca39f148c8e755498c12181c5745547a11e109c7c986a506753d5e713826d1ead546e028951aaa8b169c2d98beaa9330f14a4c5543878e4c543d655418c3a137aa9fc189298954f654192c3151554ee31287e3041954e62dd8d26aa6f4b0c5cc40e981d2009aa9ac30d07ca0d628b9c30f22e554ce35188dea39f0c3c8e7429f8c4a0a7c106553187a20fba92dccaf09b62ad23aec75d21e50cce90e85590666155a2a3c54724b523969d483eb11ca0872a97c8990a6554b63fc92c2aa573ee47e7845d1c8554a63508426aa4f5414a92c38706e22e1aa91c17f00a5548674395211cc13d262de8f48aa4304bc702551f80e247728d1c819041d3d8e312829f041d3d469d287c09e93169c2d98b7a9e8f0c348d14e1f98c64bfc5654e1796260dc458a4e139c2e09e41378e129c2f385c13382731c25385e7a4826d1c2d38567a88e1504d609dc70f4e159c2a09c47a34f519ea239341348f62aa3b16f42dd8b16aa370f14025804f279954661d4839f0679545ea8b8f5b04f2386aa8bc26d04de38aaa8ac5a70b6634e2a89c1b10b9616429f0d03727c20ebaa88c07102a12b8e2d985bb15c52c1e2de85b3160d543e31283d12a1b190440c8210aa1716ec5e654b58b7a52d2a84c3d7265554165c483751785540e1b88b96a9fb16ec2d98d24a9e7169c54f54d58b662f7aa5ac5b316c152be2d38b2ea5d718941e892ea94e70dc453954ab8b4e16ec61c54a78c4215baa41c37715954f0e00a93c2a8a719fc33a877ea80b18a40d18212a7e34b0c407c80f27cd187e1f5861ea64b037438393248ea717d43a982409e9b08c47a652618c3642c43d44d1fa4c2347a960d2c128a544ae018912a82430484a535261a9aa4fc28fdc353295d06ce0d98ef8a1af397c6ff812f1d010d9e00694b482470034005812286a3010c0544121803a005c090431da04e435a0d9c31d2956520c15582ad05424984096830507d2089c0418d9b075e0d9ca02831306a21ef43dd85f90e520b7c17091fb06be031c02181b3004e19b412243518ef20d448fd8ee5008609bc122869d1e69520e18e8ed504e609d4a4154b184ce3b32a55d2092955187e0fc861ea95f057ca4b54ab825a0c1c77c54978e8e0c5aa45c25b06bd49561dd860f24a951ce30d8556a8d309ac72254658c6a44c2a30c2311da94ff692392b50f4d489e18492268fab17e49fe43b984fa0ee43ea432190721f541908298a6db0f249b654538e864e9aa19c3c9075d0c7618e8c3101060df460d4c258c32139c61284e4a8431b5c78b540d81fa35aaa01c01f00320482390c7210da61cd29e5c70d0e264e92623c3eb03f240dca0187aa988b007400b8124984b105c287431d863a020c1e08c2505020bdc3e2936d1836310461e83bb0c22035426d8813110e4aa437d8048984b0c741e080830f8a4db46128c1b187a0eec30880d5040a4f2c4064c25863a020ca0686050c36311460d939302ea204444d8c4706d63092623c6370f8a42dc8098c47163e1d54970540d87820f7c0fc90370f8a4b3ca01c70d292d4fe63bd9132a7931d242918316809301243d34cd7a792335c67153c986fa0dac68353c78a1e3c82960c67f004a0c5a834c01d01e140ee2518602a0070edca30431d863a300251cc6fb0e65206e40d8ef8863b0c741de8c3120062e4c1e883ef14722162801c31d1862020c60d80d32006514a815c3fb205540660d79416a0070ef43fa87f70ff220e442f81ff07de0c94a794ff18e0e33cea06881294733ffca34484387062d9241bc0ff2389206e07c82e123350c763e2831d1726034c1de881b0726310407f88db026618143fa92cf107250ca40dc31d1726034c9cf8c408fc3184495447538df64b3a18ec31d0ea6034c1de8c3d279218443838813110e4aa46204753878607e41ed861fa06e522a18ec31d25822e9462980fd010631841dd861f0f8a31ec83490028c3f0c7462992c1174a03f43a9812d0c3e0c0ca104753810631841dd94b1190e3fc426d461f94720f0c0c786fb29fe40ec40f431d8106187c18e8cb70a730df464e431d8c3e4b04096830306390e5e1f29464863b04b46bd827d0106034c72f85391d0203f45e08bd728060e5c18e461f81a60ef41e192c10106187c5e08c9d01fa09f43e283df28e633cc41b92aa8c3f187c96080d3077a0f0c3e287530726541414e883d0fc252aa3a9cbb101a6206a3a8c7510ea6199240dd39f1989187e96093c701a61f1430f83d727f240645f4461fa78e09f4a81884310361c6c9fc909d0c3e0842960d4af2582020ca7e8c60aa0f145429a484384fa540c42154af810652bc60d4cd786e2335aa57cc132582466c07d94af04fa034ca8187f50265540e06987f92a06)) (q (ReplayFast.packedGroup 6 0xb846dc8e8723362942486c79f1e41241e48a88a31236184448f867b0cea1cac14083e9079255fc2fa86170c360ebc4d689211fda22e43fc939306e2241c186890caaff1e14abf96198c7214346c296191e415786b0889acabbb1f149b6557fab6626b2451c4b5051e1e1420284010c3a1c5c9b6954109ce1f0c3d9850f204e11442478d7d1b1a1b646bc88a3055a35caaa8c0d51cc136e677e95511e313576abf86429ab7114433a866d0806006c200861d204e1b746ae8db91ab528fe2028401080e14fc2a38a3ea64b05bca4653238cea19b420184010dba4d32862c3bd264929762d98642949b1c1c991498d880a1004a7189258c3a13823c2c6750cda57743c286dd218a586c94889ad0dc618cc3d98a4d0b4e3caa3c2d5dd0f0a140433d86750e565784170919b252226b4b0e961b0c661ecc7958e910b4e249452e80ff1319587633a866d0dbe4312af0d5e12bba1e1424990c52c361ecc77c561b8c3a409a862cd9b0f5e4312b0cc7b3204d57763c295dd2522143428395e102923bb2aeed2910cea1e14283866d2bba56ee948850d135a100c012801b080e586409f95fd233618cc2c785910ef607123c2c6750cda3c54add86dd1e2e3c843c287af1e3d586628680a70a0d585e1e89615876e0fbaae8c11b23352856286849a92e7574450a819512e5584e0d18940ac23182c1db9596ac1f14347e8548f92f628dc51883d50346523ab06c45d1c5d582e2f588b70c75582644388bcac0f11442ee86e2aa5b54b445c55ef81ba39b26d0c6330806101c0db8da0a94b404caf749f383f252924abc5bd0b66255a4d9c9f3258626cab02d0570e3613e2b01c60b11b5580631e8891263957fe40c9586abfb16f42d3895aab9319ec33a863707d6466c809821d02361cacae455fb8c1e1d5481255f9a72657de93f8536a56f043c95b55f58df6139aaf9c7c5218157c63198598abdf19d433f877f2bdb0fac98155eb878e0ce2af4c401080e1d8c51fc61b0abd26b69048a3f070e26b2af3c4571c1157963e281b2abc71c5c0759048abc319d433695dd88061004aee55df8cea19b420184012bbd544e31a9512abbf029caeec6df0939576e20084071f5b186c2ac4e799f5a12ec73c55c188063c4cae084551e6924ce4a7816f01ba24ca6ead2c314a72244321494f94a605bc4a7479ba4ee415c40642078bde100c2038207146e163c3bd8a0706ea2692103c61d144a4a4451f95db145a129430d8a310c0a100431085152bba4abc3cf879b116e22e43fc87fd072237546eb8db7097614c410355dd8c0a4a4451f95db0c3a2894310863b116e186c51885151bb21ff42528a2cabb74a4451f861b0b6628c273dc125233539ce9488a3f0c3628c42d9861d144a004c2008021122a03c406a86431cfa39cc45c879b0ff239ec298948cabaf185c20284072bad56d606a8e6ca3b7185cada5045a08a476c6a9504785ee411aaebc1f92bad4b1e3e392c694a3294407f8984922f13fc2818916abb318cc2c846e38dc6576c22c95d90802570478055dbabb2100c2008efaabb31b8c229845f0806570478655d78c62180aaeac3e72605574e512840b14611b8e2018f0b08a219d433686e308023c8c22a8efeaba3064c0cb898c9f5f3ebc22d846508c23e7aae7c6330c0538ce22984591c6551ce200840728e5573622f8e3eab973bfc78584571c0d468e31283d52345572633a867f0362022289cd1391b4d571e1f39006ab8b03fc4bf55c382de3a92ae0c4510cea19b436e548188c65202adec52b0ff956cead98d852b7a3c8292cc0d524b156fe391902eab7b193c32490269023204444d8534ab6f56dc31f55bb8802100c24b95b98cea19b436f55b78c46188452e55b58c5e409aad9c6531b3656ca522c623148956ce323864d204d4cf6333933c917f016445f55b18c621962ad6c76324e500de34680369d6f56b478a45658aca3adc2b48f108acb159c2b28ebeab5f1e1c7e355ad9e2e116478455ab8c26195a8b4c48d22d156a636c86d71875569e028935b264d567e23d81492a3d00de01b959e805b017401681df012940ae112902a84a720d412955a58d12118c8a855a3999e33f41b58cd89e633cc441455a180f6160c238907eab3f12ec868559d8b0648daacdd20509fe483a8eec06f23b956663269202a23344642af42d1879e0fbc1c782d0ab2f0f4431290ae9ad3043c6b44f5187c23d42acac0ff2a1d564e018868d08294fde1e2901b27ed158603680410ac1564684691fc86b30eac1d38358a7af0ab49eb48298d7220a2ac7d2530e55501ea038fe8ab1b17f42f98556ab1718642ab54e9802e53a297ed2fd040156261e187a6ab0f16f43215585a27618f2ac1c19307aa3d8a939c30d24e556061f38637233608740d393ecaaff1cccabec8d9117942ae8558642aaf71b5c2198f171e1255e635f8446aaef1b5cabac6e51e2d47e638591f8aae71c443af87acaae31f1485b556f8c42169c31f54ad821e52b2ab6c3bb0405532603a90a8a95318a4a54548d8c225232a2ac18328a941ee911907aa65f00bc997540587aa50129ccc28927314e263099388865300e4194535f87824d7a98ec3bb263923ae03988eaa4e3532493855618b065582a57c5bd295d55ae1de820481ef005400580f6aad34b0c63151cf82f2473aab3c4710ba910be352842eaa13) (q (ReplayFast.packedGroup 6 0x1004280860b040e36841f29013146e1f044bd85a70c7622dc45c8fff0ff242cc4c289db05f20a0482083c91af20d52103d2090c9e0714109813b140e081c2cd85cb0ba2514c9d4948e840f4824503864f0cf626b4305813b0cea100c33f820713e6409c4bd83a71b3636248d187c10b6606449d88a308803193c01088a30389084e9048a2d2412084c36c89a484274824327867b135a00840e28769080e28dc09d93a912f618940538403080222fc2e88a310c16145495788b71ffe56e424d8501144a12943fe83951bba37242b684f10425101e32781c50806101c31985cb0b1d22fe32780212bbe071233dc67b03891b8e08d930a8c9f482450e86e3038a22fc2e286330dae19d433686dd08024c8c78090270c3a193a45fd209143a1b8c51b82610baa482450e81c504c226b436b894112f61b8c2cd9381116e22e445e8fff0ff223649c28a07117e0f24ad689ed0702269245fd2091382241c37d87368cf7174c9484021a41209844d6860b0cf639cc4f9897b004218942d98641146222e4a3995db0ff21d8c0b3956d13d919ee2cd8021a412245413089ad0c8622e43fc930d13820714305896912f6008438b890d071a4bd45164021a41224541308013004203c451280d5297d071633d892f117e071432148bf8b36009400995db28e61d8c0c341c5838a24bc904860b11721fe497488bf1382251c98e89ed2bd253840b38717291a289245fc60b11721fe449783b70406059caf488be838b48240e28915071223d2497c95b076e255c30581c512e623d4b088643125e22e44f987f90c3a080c26d894e92e70e244adc9570c7200940098189241207140108947146224540b78d6d1d4a175c31990270c3a03c451280d51cb1252e14082f905e1250630d89f2927718d426346838c5e1ee20e2c1c50cf726b4130d5b32521071633a81c50cda1b7431c82610dc6581c2ed86e3080610049a68633147d098690481c5143a29144a585bd0c160edc9c3863f13e222e43fc8fe926e2059caf48a48838b0714130850102921244add8eec84c319d433686df0276100c78d8f091e2e3bac09e8e8709e21b644d341c5a256071433d82611cf119ee90489ad0f62006c45f867b128e16f41bb8a070ef628dc341861b2bd227cc81390fb12f606546b74683804a004c2eb8189039a381a33dc9ad117e0f1c3d886830cf619d41c483710c1625043bd830d2bfa56dc45c87f91fd2059caf483390bae3624a2e42618cea19b400d80130dbe51e488b82610486470417c8d5e838b071409d802500364ea41f287c10c66071c8fb88bf917e48241c4838313d922fe904894706fa24ea0e2c13b004a006c45f8e0f2752071475f943503b2256cb09892e917f04ec012801b117e4ea40e248bfa25626b445f813b2752476ca1a95fd12e63aec24787871d7950d620184072be1476e904894706e2250245fc451025a100c2008f091dfa381475c803103b222fa895c50525ad436e139912aa13b0f943df4e7988a204b409d840308023cfc7838f131c221acc01890db1e4213c474881411df13866319927a9b7303ec76b4d918c6e26e26adc3d923ed290e2de84e8939b3b8c79e82cb1d1d27263fc88b92b0d26e63e2909c93670ef49b8498da86a22e24bfc27904ea38624b4c13b275218dca5249338b4e4bfa3ddc3df0f7524863e28f20880b101420084e1131a138a48bc5bd0c7d21a643490228f0b02aca90464faba62872274ca532639137e71c89c91c81131e08d95c68277137c274813b0c2e476c1d087aa8277193c26f84e9098e04ec3c2859b135a245c4e0961112d1245e32188b90ff2100448389170c3a248478395c112fd241e2028401130a0ef430589070409246e1e893e68c9f131c09d87850b36575c4d689f30c3a27cc30286370c36246a26fc4e9098e04ec3c2859b0f6a1ebc3d984df0c0a193c4d6861b0c3a26cc48dc64311721fe44c28933261a4b0c7f4891b2b92253a499c9cd076e3fa410283711266404c4dc49b3935a190c45b88b91ffe1fe44c28917139a25a47f4837102ea3f9c4dc89b3032247da48bc64311721fe49618916930b27049618a2489bf27cc8138d9109be1f0c4d6898513821c1c5124985922e58443838968922f58444c244df93e61014200892109be194c4d6932312fe2872274c785027619ec336898d0e3227cc27489ad0df6166c52844e98f0a19d4201801b0026100401091db25ae35e48f884e909fe4d346b58a432b8a245a4e4c4551cad25feb08897e931b19ec336861d0e31131e26387c50cf619d4935872a898f04ec33d866d080a1004a7189c90c5e4ae48ed84c70e3241744c649c98e361e142cd89ad1aba1f143c2813b0df60f0c0c789ad29c6166c200864311721fe46ad89c90a1a39e26add30d2586246a4c6c01b0026538c4c680ab1ab6411448b492180261014200802109be139c28080ee914719d433684030802029c490413b914604ec77549218dbe126a451c8a30cf619d4490413b914619ec33a813b12430be4395413b914624846bc867b0cea1cac1f489ad0f0a166c1e4813b0df6294638d8d5c82770a0433a866d0036004c15f82bb027647041754921ab661e1248fc3cf07dd2436202840109b60814512890781924122451c7852b660f2433d86750e56228c010801301e252544838401135a1434b0c890d206a) (ReplayFast.packedGroup 6 0x277e38b82c087e3293c1f8896f87360fa41f2896f13be28ec1b88a1693bf297c312822b044e58444eb927113be3ffc06488b705824e2c510c717144125be4bb837112dd297e48883711215277e93880fd2465263e1db83ef10b2216c7ff87f9040a177c305898f13be507c4934a4f8cee0fc41cd866f045208ac1138a4f0582050c3e183eb266e1b7c7094a4f87d64b8417c87b507e20f2c94f92d7149e275c4bb900b1451293e1db83ef10b221847ff8893262a293c4c789870c163fb2527d0b314be189438b938b149d4a7e1f583f102921f0c94f933793424c8e4b0961113514c564ef896bac2225aa970c2f90032007c1f5812aa53f19dc114822722a6384a942c22d044e0f1419a45a58b4a4e0293ac51510394986281918ca1e318c410e50e5878a0b02733cef11cce43c472f493d83f224f2501c1a321c9195631685c10ca92796114822b07ce498249ec3eb206d0da61b489e514060dec49e52718c4a507a8dfc3df237d4436282910ca37f08ac11683c3237d498608d82eaa3b719dc3378229044e1b7c86651c3845608b41e091bf9af20eba8d5c3dd235546e62da95c2a3570f0c81b467f8cfe572a764c67d0cee1ef476487b8a31b185493a518b81fe04ca764c3e90e55250e33e801f0c8e4a7a1fbc011003e03bc9b683f6926f0c0c1148ed712050da649b836906ca250a49bc93706de27a273dc019003e39ea72dcec9045608b472d918b1ace46344d083d907860eba8c6cec9231604b41f694f09cb73b240968011003e03bc11482271cb6099c72e518b825a004400f80ee9d933b2474f4ef19de243c614a8ecaa00b35e481b4ec9825a004400c8227045237ec0568ec9025a004400c8227045237ec056826704ea3b7c2498eda9d933b241378ecf09263b3274fc0d3132515464ad85509c5b1ddc6d04df38ef618cc879898504c9379e3b19004928f251c6f981df1d3d251e0ea81d91bcd0bc6178894705d51f267198e2c81e3005400580f087eb0f741e187c907e943962d0949ca16318c450e5095879e4fc23cdc79b09b5419e3139027886613ea144c28923f140260ca85a91ec508661f3811b04313d4697781349e1f16a431f4ec795021ef273cc621146139ce29181bb0b2539663bb87730d09252e2d49380856b4b8415a937c8a6f167428a863d227614da0e2c28112960be41759035038a0ae2706c62f0f8e0f7c3de4ddd8df653826e4c55b2682155a6d0c6330f7135beafb82029adb1f0c1e387a89abf3ffc859489b8c5e185c3de8a810f7d207630781752bf1168e0ca85a2856b226c40e42a985520ad41d74c3b814a027c01340bb8176011c0094a818d861eac376818a9493173c9484a4580ee41fa51fc6ed0d8a1a1251bc4e3048e3b32518c6070c7d28b628a86210ae12896316918c943b1854281865a940f3d1c3bf49f38dde02fc2594013802640224f8c0131ea127b6009958093b7004caa149c1802650c24d6c01327c1269e0099260934b004c9e541bf802606fa161c0130585261600993a692f7004c9f6497380264f7a4b4c0132355258e00993f292b7004c9d2495780264f6a4a7c01324e1251e00993368383004c0e049418026419a48ac0132629038600980e0921b004c9424907802643c247ac01321c922be00990b08d17004c457418b8026062a342c0130d09009e0098026811f01640ec808e84a31ac402d8273005e23d4128868b06ee0252345c68b23721f9a47ac05b0d1609cc0178831106642343f4823507060252268d07d0ce212ca222d08f095e1324902836d121a241c48688f5211e132448a8f09002648142a5908f095a12bc26484d10bf217f41b686a9044e3f74ace93e90a3e1a1484a844500ee086c0a6952114d62a0454f81951d71245648686e5240a152c48a959d125f3c343c68f0e922b0db4902890d0a9648741e292730b8a23d484784af099213442fc851f212a3c2403b821b029a54845408a9f152e068c75c490d921a455c84784c91e11243648685f9240a423c26495ab0c020db480a8f09264e51e478a951d187616fc58f490d8026423c257920506da014411386e5122a02bc013851f239e48dc486491580e2243678587911e1923d684784af099248141b688f5120f41bc28f909500e23c2247ad2050a96423c26486010dca3c247ee932711ea383470448f59db609c478b48d1827e50aa45fc0712315228e02691c28cff19fc70184531c0119fe230845b1df502ae0a780aa8cf70114214425da35e0d7412e467585f202b2336c06f03d5193e60a8371182d101e3669560880b0edc305955d0409100e0b7820088030ea41cf833484c3014490e91d3237d03a600980e301d1084e1098b1506fa2c42109c3830712305a0e2c0130d464cda00dc00f11a1004e00d81c500260e1c4b142078c1600920e2c01304c2578209dc3d10c4a00961db90ac8043059c7f4401b92d20712009c1c52412009400d864f0cf626b410982070c6618dc51b897b0b4e004c5039453039e068c76385d1291d004e327867b135a482401081c5040e18cc51b85a70c6e25ec2fd8a2d014e04ec33a866d0036004c1f29381116e3ffc85989db08020be482091c1134a1b7c88b44018c9e19ec4d69209040e18cc51b80210b4e4e0445c87f90c1627044c2956b0a0203242024207a412193c33d89ad0042071451686230276))))) (q (q (q (ReplayFast.packedGroup 6 0x3bdc03591691d1e3cf44e684f1087e01fe43c834704a500be1198f3300fe3afc0178f1100f6421a017c03904663ccc0178ed31b2e013c03f8ebf23d23b8c1368159227a3ca40f2822708b6111474780730176004c73580c30056000491787e50ac620bc3478341039e085c2a98251240911160178ed304663ccc6cb8039009e01fc75f91e91dc644f4794845b04da1f6c79e86bb088901fe01c82331e6644f4794802f1da607940408d97032207d42428f1111963b8c451807500fe3bda242c03904663ccc89e8f2908e615543c78f40805f08cc799802f1b710c9e8af8ef6805f00e41198f33227a3ca40178f410aaa09462428f1e805f1a4c017932f064e09cc90d42339ae608cc128444d817639aa128c0390aaa38ca01cce731e663bdc79d8251007209e413a826f1c1e3b4c7718045225e30fc35492050486091403782ab0cea49cc9dd40399ce63ccc719825100723c4479d8e731e663aa4897854b1c1e481422e802d104e3b4a128c2331e7500e679d8e731e6611c401c8ed3240a152c719424fab3a3afa01ccf3b1ce63ccc01c8e5b1c1d00e61278e731e661134771803904a1113679d847120e1093e79d8ef71ce63ccc7548d970d5e1ac43568f111dc63cf423893272242238447682df1da63afc2b18e0f20be430c02c81d302aa0d04402423389063c7a01cc4511ce63ccc13582491e763bdc02d845d1e223c7c01c800d0016012c9988e6b04662094417824f058a47ac4e642339e763aa419482331e82469c79c40399e763bdc6cb8d9f1e7200e414782951cd6230426c81470cce48440798eb30a8a480c22640399b3e3ce47398f3304d63aa401c8f3b1b2e021c412882f049e0b142be872d1e7915f6362872b088e19a42be8d669e7739cc6b98f329d8f41c47714215824a08548b94e9f9e521e2c6c0cd811e8939ee8388f10888b447c78f407f801602047948e8f27ae39ac097844500fe16542b286c114fa447c0a64445a7ae4d8c21886bf08e6479c88f9205088a428a739cf1f090a1b9272ed1ef1e5101ae035813d22b9396e8978e338f1a3d026f3cf1f12de3cf26dcd1571e2136063cc8f409ae71e447944d6b8d321a5c3d24d67885610b426ac4d509924372296c4610a59357e007800b039530fe0218806862b188c3108c3e838b0f841ce8313062a03840e24c4787c20a0417582550792311c07081fb29ed311e1e483e1050235e485281c493d318cc4f44a4f87c20ea418a82f0945b16745164a258b8a379a501c3d51405100e3078402944305d4afd4a0d83f251b24f9c45b1c6527a60db93f88cab184c32a49cb8b8228924dac6351ce519b61ec909e892b12543364997878e56b24c7c61d2ae5258e1d28962930f01dc83d44d389a627ca4c0c70f274125be23d918692d73bcc9f54965845a4b0249bc3e92999249ea94951a9223189ca1148e58c6e2392485c3c9188d1aae37286aa920b18cc13282891cb1240e3198e590f7923fe31988f787860f7c44dc7c51d8e26e2424c3cf0bbe178c27c8849112a0e3c9cb47e381fe13e23dacd5f116d1d4e3e1889a87ef0f2438b926e858f08ac11683c91af20b1c1d7436988a211748c28f128697382c13489a0864314142e990f6858f0fac77c91db0452006400f83e90f6a04ac7408db913290a4600883db12220b1c148893d078e0df4482429180220edc115822d044e23dc1e883ef10b60d2c1fb8ed51cda36746cd83af07920f1c47f890505220a5479d83210f463d0a1a5c01111ee1f0cb088926858f00441ed8911076e08a41e583e907d60f94481940312160fbc42c82c70f860da2163c3cb1dca367474882c70596213479f834b0f6e3d121edc3c307be1f146cd903686d31ed44b7893681df40b4771401187b608ac1b4875307ce08b40fc83af0792396c0968011003e03bc1d889970452182c6c087e31cba08143fc885b11720fbc7f6834514191f8e30580d3136a272c1e68623215d1d4e3a989970c160edc3f18405040a1fe445c8fed130d1f8e3a989970456089c06480d501a658444b289808ea7265c1ed822b044e25dc31292f9137a0f243a980c901aa2884160475387b6265c31292f9137a182c32088b90ff2081410083bb02ce4a144f44369932e0f6c3a9836913ae25dc30583f18c4a1f8c93843698ea6265c4b583cf132e1d4c1b483db025a25ac1f8860b0456089c801898f1fea2604064896592ca0f244ef43f1825a500c115822d0c4a03f4a268d6b1d023a441d883af07e20c0a4cbc36907b6020c4fe837d14751d4e0968e7a87b71d4c4cb812d0022007c07783c307b640dc33b866f0452089c6b98d671d3e1b7c9b3499787b60bdc8e1475387be1f141e19037025a293ca01801100321d4c4cb940d12c1410e1db9406a00b0ed4a264ec98202580a6c0c9bd25f628a24dac0d31369297e1dd84da942f18bc3df49c3a8a2511a1b4c3690786270a1b4ca5f0c5e1f0c76492910cee1a044e183c91cb61dfc2e483689387297c31787c31d924a4496b8a170c2e19dc33780110d021eac3d4933923e21d9c4e185c125b5297e31787c31d924a4496b812d142e185c33b801104561a041e387ab267247c44e183a7140e171c2bc90430a15270e3178019025a19f433b8011045608b41d790050f7e41146be8d670e564cc48858d810cea270a527c1f92355285e09687c307ed) (ReplayFast.packedGroup 6 0x1a427f85d7005a1e34754854f1e81024e0098f33010e383c0178f050062369c25a8069810e383c0798f1100ba02140178f050062018c049812d002600f424e80690a19018e0098f3301e63c44357802f010e00f424e8ef71e0a383c0188d990fce1f9482990cf2b4a369c05d933f096a183425285150c4e213c7a288d90ca614340a081471d1e39ac03180370e6503ce01e84771e52004c3c88f3281771abc96440879e3e00f40098f33092235ca042c0130db23cca02cc0131e661ac4763403d9e3e00f4707805900263ccc0178f050062414c6d384b51e8a021c794878b1e821e6479c8037010a3bda043c03d1c1e01640098f33005e3c1401890531b4e12d49968f44810b142c0a38e6a80b300f470780131e6609e40098f331ae61f9c0178f05007a383c0188f45010a074404a805b00b201747718ebf080e3c42042c7e7005e3c1401e8e0f0062004c79986d3010a3c4478f86530bb6160c75f8059038a024a042c873007a383c99f85630bb6194c78f40698ca63d1201ecef700263ccc01e8ee311da3cf43968f391d3e00bc78280131e6600f477188ed1e7a02143968f3900d23b4c03781eb1d521f4c6c0408580263ccc04282751da5021601e8ee31dee01a603491dc80d70c4c0b2403d80263ccc137803c80d3052478f403d807a3b4c0348f3926d23bda034c03d1da6010c0098f33005e3c1477b8f1f2b3e05244688f11153602b4747806920a600dc73582ad2abd01a6034883110e648a40808ff2807b004c799803d1e2201ac79c872d1bcd01ae0098f3304d600f478880711b0200bc78280131e661e2c3e98f2903d63aa201ec0691dee00bc782803d00263ccc13580811b323c7c0a48a9b00d63fcc4148085106248a41628301042e452a042c627007a1a24829908d1b4e4d1404384a50c1a145420987fb0bd901ae01e826b10e621e48468835010e46949144013802602ec707401380d63b8c02d802f1e0a00c46cc826d01e63b4c0428013106220cc82987e910ee4ccc04a8f2903a2077c0ec8ea91d7e0564477882d1e223d0441490ed0d22189c8689151094a18342948868810b03cc769802f1e0a114422b8f110d7e0212009c06b1dc609b402d802f1e0a00c4009886710de433c3f59333012a024c79481d103b204b40908ebf11de3c44414856311d5004e0098f11025e3afc03d90891e3d04be0798ed300d63b8c136805b005e3c141a38065049a1ad41628f3d23523ce401b8e6b27ae3bda009c0f31da601ac771826d00b600bc78280311b2e22d4914868f1d7e0b141a0801310f21fac999812f012a024c7948ea903a204b40268159105a3d0434891510a4e06341958331016a04860798ed300d63b8c136805b1e3e0944247858a816b01cc10a8120802701ac771826d0d1e0d0c1a09229058a22d475f80f31da620a4876856300263ce48d489cd275245fa009c62700b600bc7828031044a3664346959321a2145430684a5002621443f3904d266615ca009c4a50c4e3afc113802f1e0a0fe46cc8515081a1834428904d0ae61e5c7548157009a1f3c05a810700263a3a079c06b1dc609b402d802f1e0a00c46cc869503ca08cc3f387e520a6423441790cf23fe4d14865823523fa183418d83231e3e03cc8f68f1124521a3c41490ed04fa0d1428a8627094a214a079cf410d320a3c0178f0523fe12d49a290cf105e01ac7718ef70d2a08941fc8d991d1e094404c8f39006e0a4c3808e6b028e03cc8448f110d7248a441487cd0592145442a873c82af14640ab937684a33b8c79e89cd23e508ce0358ee300b600bc78281e521b63aa413680312666024c794812d1e3e00bc7828695091e085c11a91fd06323d04808854f2621085e415886d232647fa0f2c06b1dc609b40178f050062114422b84611e223ca478f86bf11de3afc8088f4123fa20ac3f48f45011e194c0e2c12d0a1d04be22b802c80d700bc782806b1d5202ec707812f1da63bdc8af8e8f00ae45ec86d412f9dee071405d8e0f22be4f5c747812f1cd5071678f81c50176383c0178f0500d63aa401d8ef722be3a3c02b81e50fce414c10b41e5a2f602420e2c0bb1c1e01ac0ef8ea881774d2c78f406b9e3e01ac360802f1e0a08cc70780bb091e11e47948f110aca0174a0981c50a5a429c7a040bb9cba08cc707802f1e0a01ac2b188e11e22115c3608f271e7208a46cb856500f2504c45180bb038a07947698e8f1b661132119c06b0ac6125424984811e5215842b24217805e3c148f791451e52451c7a0406b80d61b9205dc1c51cf61b040178f050062115c77b82df010a3cf43708ed300c61a6443995911e8101ae0358f1108f23c7a035c06b1c1e1b0421880bb299242a4a09825f1d1e3afc98081d91e3e123c0fa859516822c240878b7681770c9c74780bb1e3d07166cb82731da63bdc02691c929ea0b6c195901a817701ac707805d08a200bc782848f1e5202ec21c887310f2414c3f59147265e3d049038ed2817713c479e82df1ded01ae03580bb0ac101ae03790a90d823e2c1f091d706ba01ac05dc4931e3d01ae020822900de1b047c58313004e42a46cb91cb1da61254794802f1e0a1fc408a81c51cf610c42298595187233a41188c7e805f00bc70782331e6601ac88e8ee280d700e41198f33227a3ca40178e0f091a1214788824900d21ae42b08ebf0aca)) (q (ReplayFast.packedGroup 6 0x19f431586b113f6430453146b18b82295a356c6290a9e4264ab2469586d24a4434a862b0c52254c2e48a5a8d2b1f0c33ec369076e18441e883ff07fa36743f694288cdf1b5c23344698f864b5c07c913f0d86142cac786ed08d114f642b88dc88d303e4379867907d60ac489f863103f2185c948931f0f4a40a42c2853d0a490da61db861107f20ff41b4839b0796185c3e187ab0cde0fba1b4d2910b3618bc30884c107f20fec1fe87c304a619f43df83c9078e1a54440888b097e03744b389c508d2119c77983688d2b205c96189b706ca26c233ec3e52522094c1e3867d0d270df44b6467d8c5e0f943e187bf0f7a1b0c1fd92d7043a421478946779afe360c8ab8d8e8cdf216c37d866e874f0e9c1d082528a8b0f2427bc3e904a51306895854525ae13fc33b891d12320fe41fd83fd0c2e1f0c48580f912021c6c06e87070982220c82b942709ed19de30b867d0a8a4b5c27f83f907f619dc3e1890b138e03d40698e7708de39d22a2d2d709fe151447c89830cee19f2347c1c30ef65192346c75510391a2e1fc83ff0c1e05bc40894a08cfb19f4941818d07f20ffc2cd85cd0ba628bc4a2860f02de14d444e881706ee4dc450283b10ac11a1693f93708d03173432c467d89fe151431783f907f60ff430b87c3031a288c515897907d603e4485871b137e184438384bd1106415c9cd84f68cef0fe41fe94470c22496233ac3fb07fa18ac83c821080230be400845458a8a4a42337c885097918361ff83fd0bda208c107458b8c2a43fa2b2c61520d9155605381f28aa348e442745458b36171c2e685d30aa225644aa8a03127e18a41ff83fb0aaa15bc450860f0a8915563b487c3223515462cd83f907fe159444c85550c1e15422bec3cb26f915562e385cd0aca22642aa859b0c52153c45388232aca0634517455594c6183c2aa45658b9a171c2cd88a10aca177c2a7860f14c515962e685c70aca18ac3148a5a8acb22842cd854f14c6155444e8817031a528451a456187ca094a2aac59b07f20ffc2a8c16f0a69153e1ff83fb032a15c22a2c3ff0c2e22641fc85330e9a1d546b689388a5b18d493d4529877e43aa28cc6c9117d125608083cf0c4621248578fed071e4ac445b4485844e0882240c5bd16bd11e623c8fb708ae3f3223cc46308ba3e92226c8b30425111618695ea887f03fc1068439903249a2209c3fd07fe1fb2206d34b1c0d101e1b8837706d62d1a1edc3491d750d76023906903110d2e30b83450f561e941cd83c70d4a3dfc912434589ae54a2193c3df078618741934343a7520f94a63801a86630e8c81c432b87d20be482040118022311a193c01111350c8e00888f6863f004447f431d8022240a18dc01112090b6e0088df2859300442a842c7802230ea161c011147d0a4e0088e5885230044540425380221d4a074c01101d1094600889f0849f00444f6424d8022276a11ac011063908ce00889a6845b00444d241bf802206fa115c011058508a60088984844f00444bd42258022256a10bc01128b5070600881c0842b00444a041eb80222452070c01101c10796008890c83bb004439f41c5802222ba0c6c0110d15062e008818a82cb004434240278022009a097c2a9048504ae8ac87a8803312944884011802200648ed41118a02054a079c50325ad022630985d88023022400888fa81130f6c4d08089003227944ca83cf076e0b1c4c9827d27ce3be46bd885910b621343fc80f30c161f0c4d440f3844e00641638ecb1df2264c116820504063bc40b3831f0f421e6419e89988113006404491bf134102264b083b701121f0c0b289a88113006477c4023827a466a00fc3c70ecd00661ed802314520a4433e86770452089c00c89772336574409e872b13ae1c8c768834b1dc100660448209004628a433e86770032007c39589d70256402a044c02314520a4433b866f05f20fa44d089bd0db2022451d87c30dbe03ca044c3bd052208a411582270c163fb445c88bd0ff2236410287370e6a0a5438d8ecd02820bd2011c089004604440979323076e0e1449581658c16565a0abc723021e2124a87412f92ba0e144d441118cee19bc3e186df01e60e24498408980460a4433e8677127a0224088958f2211022649e83c7011225441bd89f4811324f41e383b10c460224097860b215e0dec1e789d0825f24d41e781218c1642ba088c93d078e008c4ae837b13f90226ae882908047022401182910cee19bc114822726461b7c08881491c25044633b866f0452089c36f93d880470a4401186810c5e1f0c30b92d7252249446cd85c90a4a250a044c2910cfa19dc34082b12ba257b40d7872b011103ce11482271daa03be79a826b1dc902ee1e28f4681270fa450b408787ce50ca042c1dd03b2381a034cc311712468c60e40658c3a1eb2031d28725a21ee202cc239138100f603780430d4e4702017c15500be1f2a016c05f016e0442009c02f1e0a004c799802d08a211542318f111e3e383c01e8ef720e2567c077403d80263ccc0178f05005a118c7078f1f08aa3c4401e8ed32b3e3bda01ec02d08a200bc78280131e663c7c22a8f1100b2118c707807108be3ca477b907102923b8c8b68ea9218620944178065049d00b678f80871c1e03cc788805d010a00bc782803100c602540e880131e661abc0498867219e4cfc2b1803d093a) (ReplayFast.packedGroup 6 0xfe41fd8d8b1afe558c6c145ed817216f42d389588aa315442f68a3506e20df4509899713f517b62a880b90c4a169c36085ed140a0e1c4ce45ed8aa202e42d3860b0fe20e54ab7932b117a21fc4cb85ed06fa209448980ff145520964cb83f907f6268c412885314361b6c233485387f20fec2e880a71b4a37146db8d6304d209c4239836d1b4520961fd88250ba241846e2482587f623846c148238ba215522f6c9eb070e266a2a8c0b90c1615442d388250fe1154605c86250c160ffc1fe87c514b615444918d9d24d617b44ee88232165154605c860b0aa1209630d83f90f8a13f46e0854b1bb11a2e98188268cfb186c0e287a4889f418c2278077220516d653187b713f50c2605c85b50d1502e61b4830914ca02e453385a106d219f451e87c507be0c2453287b7259a27fa33ec3690612299430780b914ce0fe41ff83b70cfa26441e885a1140628641f287b713fe0f1c1868825101a225c101884b8a66059c3a69296904b18a41ff83fb1ffe227c107923d0add1ede1ff868c8cfb0da41848a650172299c2d083b70c1e0fe41ff83fb14c2189c1a7880d112e4e4c101853313fe059c3a683c7252e28643b782b1002619f42278d828f17186c3d487a5073a1c443858225059243cc11444fd87864afa184c369061228f41e187c5218227fc1b59235143113162e880a7082e1404250434f8c4e0ffc1fd83fd20ae227c2b88191220615bc07d8769275613f2184c36906fa0dc41c489ff1432265c4af421787ca1dd43e040b986d21e2c05c415b8a424fa205cc369017218cc3de83df1049050e3df93510736085c30186ef0f5502e61b4877b1432056c1b480b910a6299205cc369078e050c2c685850eee0c2426283690c66215444e889502860da41fc83fb07fa1c6c3d786ed0f4e29843a680b909e6257c315887686130da41e3814303221dec50c8769109621a443c87b710921c9c37a85f513c20ebc1e98309069e092c4d5487986d21dec50c863313720dc451e487783622642434c369078e050c2c685850eee131614981eb098a1e9c3c5c7c5104913161fc83fb0d421a5c7d18f9d0f163e7a0a1c3690ef628643bb83f907fa214c532860f10d21ebc0a1829306d627fc1e3949103d621244e787a70c3a0ef437d8a5501ba13148db888a82871ebc1b48a650c1e28640a1815b86d627fa0a1c369036624a439389e10dea1bb43db83f907fa0f1c42487a7031e17d452a83af02b6050c4e783bd01ba1c1c25f93352555050e1968369058252640a18147128e07b44af486986d218cc42ac9b91049214e1b48633064620964128a3c90034ea428d8637220620042c94851879e400a427c5012815088631a81c104411816302831e8887146c20b94cf093206040bd8443004e03a425790b8909b0a4c18e8da107d235d2424c7af052120d620b85012b1a1382296d1030a5a01dc06182270249209e2de8826906716cc4c448318b6628ba417c5a7105d1fae31087ea905f16cc53148278b662552412c36906e20df41c48a1913fe498c4af481186fa0e2449c48058c66146c1f581c127520884a3288018b32170c91147fb8c4628aa098c3eb0ef604c23f8c3ff07fa18948d947eb8c46296a3f4c633064d1f6e321887d11751f4e31184f48f2f045c08980268d830ffc1fd86c08e7f22e4957454f8c420fe41ff8607255e153c45c87832a5d1ac608b93008d5b0fe41ff83fd1b8246ca33ac74d20610c8e30d83228cdf18dc193454f87fe0feca53904f1cf113060c882b086d306341b48a2b06d219bc4bc87c30a9e19d451a84c11436167c358810f13b20fa404992250e361da435646b18cea0da451a866f12f218a43e1854f0982286c2cf83ff07f60ff427a9265111e281482686b1223519be1b4854f0cea28d42608a1b0b3e0fec1fe82b12336064407d93611455153e1b4818d14560da40c68675146a130450d83ff07f60ff4313866f128a16b42a789790562466c0c880fb260d19be0c68369149228ba2a7c67506d2063451a86290982286c2d6854f114a21fc33746ad87fe0fec1fe862709e64c142b7467d87fe0fec3564675831a0da433a8a2a868b0d149a187a48ceb0da433a89792522130450d83eb0ea60ac42c2913f0dae1cfa33ac3692522166c2e489450982286c316862b07f60ff4337887b1ffe415c85a84f3140a1c6c1cb455187fe0fec1fe867501fe18ac1ca85508cef12b40b2444987f20fec33b43698cfa0da4224961706e2260c505838924da2532224c4490dae0fe41fd885f10fe1e5c23347cd86e224fa33ec67d0f2f166c948473f8c5e0fe41fd86531f361cfc7dd4753a336488c472473fa68e435233ec4490dae0fe41fd87c308ce21f446b87350e6e1c6c37d9109031d1126260844907122522224c4c10c5e112442d83711412404c4be891b03ca2712224c4c106d2290433e897d0c621cfc1fd82b125ae1f0c2248f128cfb226426087530cfa25242e485cf1496291c5018a21141227bc1e385608ea713041b48a410c5e1cfe30a92888cdf0fe41fd866e8e7b085401384210ab11c062a387a48dc31d8c81846d38c521b060d19385213215c235dc44720fe199c005842a8d6b1644364833e8ceb03fc33a46b18ed215ba356c41324251a5640081a48cfb166c260868b0d5a291c2e08a4a86d30da4948859b0d2a1a2c35687c306f6))) (q (q (ReplayFast.packedGroup 6 0x1fc600188a88ccb000c33247d780061f5a3e7c0030f9d1fae1e883cf175d1e6e315879a8fb732d48598d348f9b076c76046c188161b023dbc0fd01fe330a3b8c4970d9222c2360cf070d5b194c77f4695824234d21bccb4d06f22c72349c49516ed1a2e1e68ca88cc7314424a8c8a8cc332f46a384958e461252306d41d203e072a2f6c62316ed16d664792fb1a95153e9e88a068a3321647ff93b51a9d11be3118be6889f3d24224c5d71dd9104eaff927087f70fac0fc83c31b221f148f082e722c644fa090c62b0241050e1e4825282431c8c08790b320ee49da049c0931522048456f83eb02860fea1ffc5df0bd21d8ca70855d0df6490a1a7d3f10e0e03749618393283253b2090c12101262a441fa834e87fb175c79543fb82420d3e579862315dd04860498a9102422bcc1fa8adf07d6050e0a1825314fa0f1c1bd8ac8869b057c1a6412182421f141a78ade87f30f3c857434f870e2a7a1a6c079039504860498a9103f204849b68aeb07d603e4485913f0c362bc49c588b90ff24e4c564949112e60c26361936527ee0c34a694121955a04841908aea8243024c548913f01f20c2456f861d02420f3c1e68abb15aa1c9c1128d6b153e0c1c962412186122b7c55683bd02410c260498a910cde0d3c556409386120fe456f80930f862bcc30583b707a242ba049c3f915be0edc1e8809307920fec27b8abb07de0d3442c43fb81264db49e043f981261f141fc8093031a2bccaee8aeb27160d3445b43f9a4ba2aea1b4c23b066d0d367ff90b315dd024e1a68adf07a22ab49f3885b10be1fe446c83691576584457987c309ee024c1e3871b0e4e1ca4564939315e228e433e4369955a35a4577434d955a0f0c0c687c515e618941908aeb0c3a063c385871115de35a455d834d0f8a0f0c3d4875b04520b2456a8375153d0d3e57580f52bdd0d3655683c31592063c95a9461153d0c86a96938a861318ac57742918dae3f920a1c18d15be18dc809837115a902e636191748073185c96b83210a0611a2010c41d261d001630c80e9084244b2001c3fd07f602e400285a70042296c00180fb20d5000e8cd8002804300142cd800300421a3c05c85bd07d648241fd83fd007241ac07d90bb0f9a251201cc0b9000a16f400183eb2606254a010c0b9000a000c1f5868a800f1b24227400581720014003862300720c241b88a0e800f050c00280070172182c31f88b907120dc440887f9127e0084222414380060fac05c860b07f20ffc1fd83fd26060ac401c91b31b1635fcad08d82800b482405c87fb0172182c1ff83fd2366050c05c860b07fe0ff48d9863f116e227c904800514360fe41fd82911b8a36c42418dc2852348240028a1b07f20a446db846f1b9d0a4690480b907f20ffc1fd847108fa36ec3c094a71b7e160451a4143800e48241fc83fb1bae372c6de8471000a286a003c00307d6482405c860b07f20ffc3a680070c7e22dc45c88990a66050c5158a2f069e1d8c51a89eb270e4c0c4a241438286001e90480b90c4628ac05c86230c42000c1f58007052202e43118a5712a61d8c1bd89f686134c4c00142918172188c1848953007257b40014143876e02e430583ff07fa46cc1ca90ac80731fac05c4007a606296a001c0030172001c01c85a7131500e60038003241225e405c88330b7a0dc449689e912e1001e0018039000e262a01cc003241225e405c83ff07f618849c088b7113e15c4a5381910ed20d244b883e523ee1a4a003c007000648244bc837112e227a41c4892c800f000c90489790172182c1fc83ff13121edc4b683c70c8622e43fc88991fd214cc1b881670e9a4a5c4b8400581720fe41fd86d70fb6119a001c0b90c16000c3f88d8b0a9e0d3400180b90c161fc41c886250c7e22e43fc820302ce0fe41fd84491afe360c2a585811b2a1e0401c40038a9e0d3428d861b0b36000c3198007264200143d4875905223684716814285230a44161858e800b18cc00240078c66146c30d87a50f561d7c002c39b07420c7498f87be80070da42a7834d082602e42de80b90c4a182c320834d0a4e153c2b180b90c16001c0028003116e22e47ff87f91fce080c1be83710d2a05da1b4c54f069a186c05c85bd063e25141b489e906d62812209c0b9076e0eec2de87c506d3186c4a28a2513d50d3605c860b082614641a68391076e0da228cc4130172182c1ca83d106d30da43f8434d869a153c05c86250c160fec28c860d1ae2360c2c685ec8a330d342cd80b90c4a182c1fc83ff07f60ff40c886610b6a07c40fa8167040620343fe8d7f0a32360a330c34d0bdb1e24009436981721f14418434d8a9e02e4305836907f20fec3f88f631b1635fc6c1858108e217742b18d9907f6360c003800503a217b40d2834d20e235da2f6c3fb1b06198c330880b11ce1dc41a0834d20a235da209c0b90c4a182c6ce84132ab516d641380b88aa30f249b684272a521a943d3454f8172189430583f907fe154441787f10c7e0e4445c87f91132080c0b385ed0a9e16d451a8a6306e214cc3568a128a9f02e430587f10c4a18fc1ca8f63032222dc44f83ff07f61b04a5387690a9e28bc508837d07ca47dc4fc454f8a9e02e2356c74d088917b605c86250aa2182c41787f10f8a02e4417860b06d20fec3568dcd2ace37622a8c0b90c1615442f687f106d2) (ReplayFast.packedGroup 6 0x3072450c5990b2a4c6c2fe93e2913716cc56948959512468c565487b8bba3caa43cc5b3151d21c62d985bd14f521a61d4937a90a70c341b1470f8e2a1c3c0b247f38fe6009a41fc32d2865209e7a8864290134b94a40960d1f35137e48380c6890b0f9c24241378c864bbc09b447988f2137a3fec41f2b151fce483903c888311040b2474ba0e2488c82045218a421d2a3f5c01d0a46491234ac1b50d291f8e2d98d328fa316f42d98b748f6f0c4ca19479b8b6635123b6c63507ce401c10e81bb044d1d9e2d98bd28e8f172c28846958356009a345c8a117a10a96349802f24ba0a9431c869326da143434542a58d2644fc07c86c3005e0f740fc83c30d2a50448f0928b21161d1c15295888d2b1a4c31c890b0c3611a42eb936d0d2618e4b0746938f8a00ba345c0930f6e049c74d44699e9235445bf43799e923c5202dc7c326d900be1bc868b08d2016c31787c326da1a5401792d90e52430438d87270d2619f4a42885e805f024c345837908d2016c3e1936d0c5e1a5427b92d9078e1c6c349885910b63ffc82b87f9005e4e0c9748d4b17d6178c2ef87e2805f2e8c1e8802e8d27585c34946958126049c3db8e96805f00bc5d1467989fe105c2e6849886f3016c33c868b08d21f0c30f83c727120de233cc05b08d21f0c30f83c70c2e03e489f881b0d864d948a786790cd21d9c3d2468b88d2016c049862f0f864db463c80d31a6a1a2c5ea939f0c5603fc8c583cb11b61fcc3df85e32c091a2e3e1861f078e33843458b6324da0dac682468b8f86187c1e3838319c111a6345809300b61a546a383b707122dc4234901d17c111a63e186172b62174c234469580b61f0c317868b01261a5427b92d907921c6ca2389c3102603ec46c821f112a21ea1bcc38906f11a5634a868b0fd6400c049469580b6185c485830310a51a2e02d80931a5e1a2c34a8bd51a6a03fc31787c309ee4b641d8871b0f351a5634580931a5e1a5402d434d869a0baa34ac61101aa185c3e184f712160ec463c8d351fe2136a345ccb50d1634bc34a8bd48d1732d4697805b0c2e1f0c48590c518f116d67a483fc880b16cc64743b981aa1012151c3130545057e07a88111cd9016e02d815f01250d0e41c83b3079e09f4a8083b882bf34f4041837d19f5016e0af80930686016cb0885b510d220fa2dac60b0d161db43218fed0b7616cc6a185b528aa0df467b476d91721fe498688088d17182c1db88112a9a204c3fc87f710b604cc1f780fb079a440c0d78c6d0e8a3452330c75f04a1016e1a1805b02be584443c860b076e0a041e4809307d207e41d786610e2e40c433187f910b622e41f78fed079a34641be90f919ed198e3a1860b050255347f480c902ce0b04353832d06da1d9c97394370ba2533a330c60b0cc23fb46a3900313860f3407d930b1a31198645c87f9288e0df41b88cf121f234521a1c0930686226c63c44c38e0e130a1a1c05b02be0f243058a330126074469a8fed116e22e445e8fff0ff222143fb83431a5e1c5c818866117aa03fc9da94bb2316521ca9d838d0196034402a820302aa0692330c28107d207e41d786610192039407681330456505a330c28105820cb4617852b870233821a1c6230c16035426d8a5f291a4c5c85e84a50722338437d87fd29c214ac69c405b80b6024c1a186630c163fdc413434380b6024c0af83430eda1a2c33043438e2e0d0c30583b7079e125482183ef02ce216c43087f91126553432180c90b3616ec2d98d431a96105ca1b94ce8d17400c4e190190d151db63f5961120062f82138c0550fa1016e3058cb50126057c0e88d350c4604043918fed116e22f442090570fee236416784fb026604d4390873504e2016c22e843d10e2000228bc16b0fb219943a785170eda22aa404c38717fd1a4e1be8bbe86870e1c60841a5834a2024004415f8126229c349815f068520feb088ba282bf1a4c049815f233603ec1c49603165d1d161da860901ae1c1c454938b0bd2130c4458863107e1d12454c3b51172230c41c88630e8b0a741c993e68d272d8c28cc38b185d0a7606b870705390cbe391910482c31d140b0852482bf024c0af832f1a7a2fbcb0b83d10a310cbe0af832f06870e24b088b08865f057c5ea86250c16024c5b186930c8222dc45c8fff0ff242d498e8d0519c2407c2de8d851b12176c2489425185d057e04988a70d2607e414083e728660f2431b919b05620cbc0af860d044e072c8fd8343214a1ca439382e10452113c0e2871329b51a4e3498093114f2dfc69e808306f633ea349c8a70d26024a453cb63060a3bac2868717089e290ca708ce0914b1c4c386816491473d242eb8f8c8d270e243498b408e071b5438187369143188c080889d8e4649da1aac3550e8e532a44dd2fb1a6922563838732911f0eec10248839122511a440c04503ed03c6078909690fb174c2b2487b974603fc6454879870e2e4243bc5cf2b5521a697d8be690ab106c271468b879e1a2a429c09301ea2044738446f8c4a11ba419c2f721dd20c67f68819297520be3118d34904f4bec66147b78f6e2ebc0808be6904b507c8a4930c901737ec4059478902303540698c8490171a7486947fb8162384a017d3b51915000e001802e805b000c01647d180061f423a8c0030ea105c600181708013000c00447d980061f623e5c0030f95)) (q (ReplayFast.packedGroup 6 0x361478e86030e76134c7758e61055e3b3401a822280b31e6c0dd85e700b258440dd88bf11721fe4a238fe917be05bc1b88b0324c62f1a45fc60b0cc51e6eb088059076e06ec3cd891f07de0f341c48ba924c62be23cdc0590c1621844498663917e190a02cc79b0c163fb445c87f91fd2553406489530376059c14081f9078a466c04b80fb023e047402c82b905c2198c07c4953876e182c3cd8fed1186218c989891f07de0f34495c38718091e6e49583b70376466c39f93130f3622e43fc944706e234423cdc0fb0c861e6ca2884da92570edc989892b1186218c1f7881d879a0f3c65240b587d607e41e282b11de6207405a495183820ac2495d31314ba0dc468b48a18fa2190a40ec32d0cbd1f4e2d98b6e8e7f0f9c14081f9078a466c04b941d023e0474113805901da277a331c8bd0fee0f1409980c9289d179e81887610eb624d2274c5dd1e2912f630e824c841b260414941bb9142083430584e9157e2b6c1dd85e715ba146c2e18fed116e22e47ff90570ff22214ab6820502ce0324a688ad9094a0f2430d855b2632102420e84bd0df606ec54488fb0502476416041bb8c360f240dd45e78c46179c9c944e986fa13a227dc623094a13d2274c92d041b2284331820d09d213ec39f860b1fda22dc45c8fff0ff2297cab6931d02ce53445e78b5d297627a467f473f97a2189430592f714be55b4695816729a113ee45084e90a36083433181f90c6a13ec3058fed11721fe452f956d263a059ca688b5d2a2610c430d86030946509c83544fb8cc6083452195ed16bd13a61068663114213ec39f87d30b36172c32188b90ff213a49c98b608fa7188c3058fed116e22e47ff90570ff24e4c4a880ff297654ec4a98d028e7f34cc5e893930c4a179e3fc873e89f7083433188a10c6a179c311860b1fda22dc45c90570ff24e4c98e8b610b9606c48cd80fb09f60dac68145e79a66181c9c987f911721f8c31f87550bce2072106c66311423374311860b0c8222dc7ff90571256170c1e4861b0fa62ed407f94bb041a33344a9c19112a51f4e28d8cdd03f218d430184a30377170c28d919b037603ec3e9492b8cc6337430586230c8222e43fc88b720ae3ffc4508cdf12562ed407f93b5297608341c68ccd03224dc43198b4712b3172c27d492b914225642e5892a92b3466c07d86350cc6337430586230c8222dc82b8959199a070c27d49598cc625561ba8c168fa71f4c218951292a718cc27d494d8c16188c26d80d5094a52341c895bd2179198e450866306fa182cb0883b717763fb445c87f9288e3fa41b88bb902ce2ecca688bbd26e22bec2e5936a926b08a418d46638c16198c7f688b90ff2511c49a88a11fd2059ca68837d06e24c4c668493586fa182c3318fed11721fe47f4954d117a1fdc45b90570c460edc31a88a108a2466c07d8371126a07442e581b109f6034406589e319aa05ac09a838704e124d69898cd526e22d1227dc77b072e13ec2ca466386fa198a347d3930b66294a331c63503f2228433185c30d1e24c61b88cd28cc70f241db863919ea16cc32188b90ff2511c9b8837119da2d2c669871720620e5c988920b0e56198c04b41bba33618d428d81f90c06030c34783eb05624f140dd8dc92432025a27dc71b086213ea450c6391142182c49a8abf15b6188c32088b90ff24e4c98e8add14ea17144988938926b22841be892d870e2a52450c94d0c7224d44a989590c4a182c32088b711723ffc3fc892d07762dac52f82050192256c2dd895501fe54ec0c8861b0a3618cc2878d851d0e3c5430185c52102101c5ae80770ef61c5c450495592aa2d7a4adcd2316b652ec4f48cfc925b25643128639129a254c305864111721fe445b8fff125a337497a80ff29760e34a9d8ccd09b608140c886330ef6336c06491310e2e40c42a5c54b25cd25664a9894d0c7224d45e88bb52a16188c9c38aff12ab171449c4953ac2224d431c894d0a1e254c78a85c506fa0e2457d495386fa16ec5db494d8c7224d4287894d29fa190c45c87f92aee24f24a8cbd327262ed24a6c60b2c2218e428783c9129a190c45c87f9288e553406489530e2e2544271495397be4e4c5dc494d8c720f244a68717117e22e43fc954d01924b9c4a8d20526f1253645f88b90ff2511c5ef85b117b1252622a8f1281fb03f465849478b26163c0da9184928b1ad48cd4943884203b427149418bfa550249fc36b183924f6692939319b124e62878f148d6b06c431a86b5224524d6af6892a91c3160447040878502021a498c5bb15ad24b62dd8cd892574c4c20349299e123c5c22a845d1dfa0114702492386fa2b1a48ed393157d246656e837115a5244e4898915922a1154af349159e1a118c70149139df63c0422e8e00922307ec9ff490d8c1624161db83f88fe71fcc0728026920736bc53d816d158d24067ff88fa91ff18943118a8c91f72ad48598ada91f30a1415f40978502025a47bcad115962acc543810f25d523be5398a7491d70e24a4148e78c4649da472c6252a1923869d492232205235e3e094330d8e3e0a465c973129d22be37988a9818612ca203c8af080e22a245fcfed0c8218942d98be4916b1d9c3128641116e3ffc93885b3196522ce64f836b192522be20388ae91632cdc1bb8c9e915f0e241be8b449157152442948a996a20e0c66648a786ee) (q (ReplayFast.packedGroup 6 0x3134b008c93078e18d40fc83eb12a622c23d3c3c70ec21e9a4a4c77d0c6a2524ac388bd11b2256c39a871b072e257e1bb8d0092b71b64615495383861dec87c830d10a60a1446b49498c12188c3208723116e415ca1392768fbf0ddc1c58c1c88db1b5c205846c8efb2cdc5af877d006a29d47648b268efb2cdc9898b5f0fbe1c8c3be492781f6239a3efc63316be188c5ae84a50c1207e407c913f23360ac438d88af0b1203ec27c86030fbe186c45e89268efb18cc5af862316ba129430481f907d6466c15880fb022613e40e087df117a18ec2cd94b50b76146c30d8b5b0c06107425993192b1a1bdc3ce877c924f52d431d44b187122db2145c4b1051524661818eea9223535c36f440d8c660e5c3bd840c9003070c3bd8800920321947eb48f58db21e4a01ac03526da23d247fc41b093523e64bf8e56863b0f7c18e48f5806a1d92179d36505e51e7e31987af0b31170e3cf870d24891036174835e84db3b742e1826d0819233e98886de917f146c7d645ef8bde44d245ad51723ca127a44ac5f10bde16420ded14f037921d638b9031240e0af23dac633072d1e6ea588eda8edb09e471340358f8a00d2392c045008215620dec8f90e5501b6036807124f501ae0de806a84d73d2c7ac826b1f0d1be600e800f188a0882374cf8704de3d62359c6b304de51d2359cecf04ce3b7a217c045085d198e0ec8de283c73c5c1378eda839b07346f181e31c0d11062ff84408cbf38141368eda8bcf09cc76645c39e4609bc76e4511857e1a8c15c4441a7920eba1aecd2b14be33720ddc46508be38ba05acef30cbd01764a48f34806b00d49b68765006b00d402e81bb0c72179ca70844111ee170c2888d84806b00d405a8add0c16017414081bb078a18e42d985e70a1a0d743318a89117e36142e58f4714ea2b2c0c988948cc74c4c565843d86ea2a621aec5e715b22b7456b873b0dae102c3728fa8865b18d40d88484816b18cc02e8281058a00d40dd83c50ac618e42f3850d016a11446c2809711ee3c64331859b0b96190c45c88bd0ff21fdc3cd876d06ba25cc1328f1b0b02161414986e91e123ae437c80670d6610f42f988752aaa233c1968725058203248c5435d878a08ec3b0937906ba0cea3cdc3e90c660a048cd821d21ea161417082648cc7182c3cd92631e2a57543f186630ece22e407f88e50ff20e341ea84db19fd1e6ea5a8f14816b18e4287863300ba06ec39d8d8511ee3c6405a897304ca3c6c81f86ab8e5a3c5a05ac23b0ec21aaa02ec1bb016a1e1401a805d156a02d4af68a8907ae182c56e85b3265615ee0878ada86930d243c940b58af600d402e8ab50c1606ec38b9031016a2b6c54486b78f6a3fb22bdc03500ba29d42de86390376561c2bd88b712022a2202ec1bb00ba1adc3c2c61b14491ade02e95ed03761adc8188761041a1e148e785cb2876049c4af4785abda00d431c812701fa518a35bc63900ba57b401a860b116a1adc2e5879a8d6f18e402e95ed006a14442eec12701fa3a1a02ec6390c6606ec02e851b0ec6538430d90310e1a11042e185111b0a180c25984d3001a0054061878480bb18e401a81bb0ac652d447a84b50e2e40c43b080b5024e03f41068e89002617747438451092211dc241848f1bc23a147418e8b00ba1adc018c031227123d601a94b50c7206ec32188b711723ffc3fc857b0eda49c46598caf264a2cda3b6cbd315fe4c945e7457b83f215ec3cd40fd8eda03f45e8476d81fe04045d54557878a4082274c33926ba42fa01ac8f50376179c31c81bb078a23d43b6803511fe0fa4140860b0a1a361432094331e8e22e43fc855711ee538427489190b961cec77e954d1fd2032429882c1065a3c7247bc6330e1a1c4c4b9829304c913a62ab859b006a1db447f860b03760f1447a864111721fe414086390a1a36147a38633058a158ca708f1909d2114447b82651e3616142c086e91d723c2403386b3087a21d4467872509e2543ca9348f7878a0fa41408d8527a208a411d88f68edb06ec47a876d04720f141f4828103f24f44158919b2bda00d439f89110b0a4ea411482e10e260aea488c441124d23de14083c505820324aa648f592a64db44ad859b006a182c0dd896111ea498c47b48f592b6166c01a86390376254c38b94e112c2049c8188761041a1d6c319861d078a17744b3830d072e0f9484f88f5095a50b448893e30bfe03b43f9935b00f216624b3c60b11ef0dc447b496183f215ea4aec639278d254e4ad859b006a06ec4a9864324c6230c2c788632c29254e3b281bb006a256c31c850d1b0a15ec09389531d0d15ee31983eb23360ac4a0a8ef3278a31141b3857b120e030c301879f202d256e4ad8557006a06ec9b695ed239e1c5c81894e10ec20834093895d2876257e3f9823901da106c052952292bb18e4571893892b7155c01a81bb0e2e40c4a708871016a049c7448953871248b205ac633262602d48cd458f879a0f3c55945578aae00d40dd84412bda22fcb0888788aaf254c0dd84418a361d8ca70861b0c661c3438985570ab60a4c920858f02b611024a9c035124f21c445fc6390f37143478a47658c724f0239dc4270d4a249a106c7af0419088e3b287fc80b3146c2c7807b226100d602c81bb0dc2016428d852703760c6414786390ec6538430d870d0e2618cc14980130a1a) (ReplayFast.packedGroup 6 0xb6c11f92bc8fa7182cac146058c4a245a2f1c21d0bc6271401a8b2b14ee18cc30287d28bc70d0410e899b127600d430285e3131a4c4c31192f906ee319a2f1c93b0c6a561c45c87f90bc5266e4db834105f608744cd8bdd2b0e18cc31188b71172131c7ff87f9247e2654191878113662f7a4cdc21d0c4a181432088b711723ffc3fc90b52ae218cc4ca8c6713660c8c68948e78c462db23c0cb9d216a319a3a2cb6b1771131e9c38bb8843b1d145268745098e18e42868035043a29e406b89a28e8b131c31c850d006a087453680f52aa10c761b88b24843b18e41a0831d098e00d43c0850d0c6a0f9c07a919b1cc2087498980fb01ba16f43218f15116e161482b826513861d123c0c639063a131c286803501ea1e0407d8e6101ba232e06a85bd15522a9432189ab1b211e068cd831c8e8b0dc463444c7863a18d42638340872f22e44cd431d8f020c744738aff072e00d4534874515ed0e5e3c0831d11ce2bfc304834111962bdc1da8707072e190485788bd079a236457e87330e361ed2465caff1196275c57d836515f9239e18e878111ce00d44f68a6891cf0c743c089bf15ee2934582431d8f020c7401a86250c12190447389b7063b1e0418e86250c12190445e88c311b2218c4dc89eb07a24f9c4ec49eb964e1c1c93e8b1493b30e1c58649b98f02276418ec3410c66189430489bf0c8222f43e295711372236438d8727063a27ac3d386fb0e5e1b641908b0c93d70c84592836b164526fe1a087c50091239e45c87f9258658445934781937e1e0447389f1006a27d406b87070e8a561c45c888513d527d61c48b9893e3239c4df803513d9239e3c089bf006a561c45c87f92a791e064df80350c1218943c08641116e3ffc82b90b513e2239c30486250c82230c43188bd11b222e444280d712361c1c98b87330e361ed468048e791ce0e2463148e78f6a1c6c473838918e927c64df80350f0227b63e280f52b69239e07f88e68f0318943048641116e3ffc85a88bd11b226fc01a863913e227b485b877b0f6a004c38d850d13ea1c1c3978f190f021e6478e49f5954a0e1454949f18c4a182432088b71ffe42d419080352ae22a8a4f7c3e121d527b61c48aca93d74c5c5e849e58f961f924f1c1150232009a4edd27d183922961c38bf280930fa431992d90f7a1dcc394828105f20f2446588a5009126fe4ed89c5137e561c45c87f92a6e4b0c4f0c387170126fe4ed89c50c4a26fc45c87f9116e3ffc96189dd13bf0e2c5fb49dd87fe3f9a4edc9c513b30d044ec88f7880e232e1f482f9283a35e41f482f9050223dc8e98ff901ce08ec46549d98682275e1f082f905021ed439483c9002204646bc8097214a0c4c11e49d184260dfc88949cf8e0e4c5a4e6c8d924f9271e383927c938b497c1a049c38e36239a4dfc609122d0c06180928a90af55f431d483d877a03743838857107a4aaa4dec27d07ae129439192ba90af1824449885725651f4e97487f911720c8c3e98642936f18e4490c50d124126365738c81131a561a2f1c5e3064626cc57445e996d63252261c5e9098526ae45b871b135526c6311938b0e4622dc4d5d05711cd26a62dd85bd16011bde37b84b2934f1b1ca0949a58b7a16ec59c49a381ea398211ec0e1114a0afc15e8285120e08f40b249a18c4a0c824cec1eb27d11bde37b83ae9337188c9c549998b7a16ec2d98b68868348241a0499585fa4a2a4c9c5b3167d20d630c8834825f1a8c09745378c4214da470c58311c121a61e28868924f167473c452987da11321ecc3d90a510a9601a82a48a6f181c29b45e3806a2a9a258d2c318e90ffe0ea8fe886830ffc1a08b3b0712178a1a0c5e306820ffc0ab84b087ff178c1c483ff0bc60d041e886250c12190445b8fff041e06441be8b33124e1dec1f291f687ff178c1a086092a1e043c1c38b1a8683178c1ff834107122c0a1a0c5e307fe0d044c8c38915f12626461886311610e5e3118b048683178c31983ff0ac626241cb89910e360d041c486090c8222f446c88b720ae21041e78b05094a3f9427983f9070e1b5c1c78f3105992646311898b87122c124c4c38912e126161418285096525c61b88afc90072d7485a8cfe8013200c00445e38bc6256e59b838b180d178e1ff89710bc634ac5e795ff2165178e31983ff0bc60e5c304897712b619024bccb6b1769256e45e88d9116e3ffc38d897b2166256c39a45e387fe25dc4b889791a562f3c67f81932166043c39191a3103e178c94a497987fe25dc3048641116e3ffc4b8897912ee182432088b71ffe42d45e889838e4625f645e88d912f71cd436c8b8892f32f0c8598d0092ef188c3128bd092e32d745af8aff12db182435b4967a1560fba4b0c0dd1549254e9618b6b18ad22c61e793e68efb4b0c59043ff91621df41ff84b0920b425459643ff91621df41ff838916790ffe1e78609076e0fe41f7904310b621840b388851126190c2cd87d107fe200420348b19162188c3be890d07122cea458c77d0c46182432088b720ae22c41c48905124f0dc459a48b18c6a0e5c8da871b124d1df64588d2b195e1df439185bd2b0e290c45c8cdb0ff2254c63989b31aba377469649538efa22c45218cdb0fbe0fac31a81f903860e5c3bd830d27ee1b1c42949499d9231da458c9491962188c304877d0b7a18f445c87f92586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xedc1f7885f11b240bc58f4745889a2c2c5b988510e89270e11287c090a311345b98b6507a24fc45988851120b0df45a7485189720dca3e9d27d163d11360c687d3089a21445ae8b37218a2c9a428c44d10a22cec59583cf116221644208b6d1ad21c8c581910507d603ec4784851889a0d3c59083cf076e21441f78a6d10be23644828fe50dae44ac594444d889a2d7459387070c224b0c06e8813110e4aa45af444d89ee0f1c22649bfa41e0b0234cc3c90e261a643d649b99f523f3c2308e44867f41f419f95108f6f0a041f087b68a5f3a8c2978eec8f9338c47d787c885df1b1483882ee8427084c1c0911293472d541b88b5e8fa707943d3840707921f0c27b90c1060a0f2430b87c30f560abc3d492d72522469c386869f0a0a05248f785d9222e21344898b168f4f1f0c77c4745968604845bc45e9870e2c3a263c377241217a40af838919fd0c8e19184c68c0b25e42f09582898f17a410e815f138618842d484c7270e1f4c668436387ca1f049c883628bd3057c2f4860507121d141c58c288e8b0f1c87c87c51b2244fc37a8779044a07ac3d386a327dd18162f483238c6e057c10e83230c161d1431e88b90ff218145b589be8e8b33c49c386231a8d0c8e0af821d0c721f1419185bd0bae02cc758816d02de33ba2f4c5e924120f940af821d0e8a252c45b8fff134655941c28b8c9347252c45c88390ff2182c18683c7179e40241c9838d04064dc40b38d2d29c21d8c37d833d045e268c14c8c728bd3057c10e860b0bd21d1431e88b711723ffc3fc8b6b13711d161c48d2e8bd3182c1f2815f043a1f141e189c30c7a22dc45c8fff0ff21d145b5900905b647141c685e901f64dc46778ced0646186c41b85fb09fa4b3c56187590ebe004417d8a4f267a25a24e1cbe10c4a4e1c67849bf870a30624dcccdb2aca1d12154d4e10ec61bc419b82a920e926de30d8763102926368a489b292f30f543b7909a924324844064953850e009a490c89f2045232e9618c708d1734042198cfc832f065c0ca8bc28cdb2ed493a8bd28c7b188478743b5876a565a261c4c306410c261e4830d11560cf43b18c0e82bf0e240af422d8a1a36120afc22d025a0c240af863901ea466c07d850d1cc2035c4654535a6ca1cac363866c86bb18dc1f5940e86a7175c73e43098c1208b409682a50c4216a431e88b711720c2431c815f20ae1fe4286863707d607e4096821d0c720ac47798f151b0e175c30d8353136e101a1a9c12d233603ec158863707d607e410e835306ba407c1fec39727890d4e09682a50c4218dc1f581f90c12129493b91b30e36144c9d4860306a62614a194397850602ec9e14309845a04b40af87c50c6e0c8c15285a9043a0c2214ec60d0561057e116812d0c12057c31085a90c7a22e43fc839707fa54dc1fe822d025a0e5c304815f0b52188431e88b9107222dc7ff9009106e0e4c1c6829d18e90ff631c822d025a0e5c304815f0b52188431e88b90ff20ff4345812d0a1a36144bc83770a691a2e116839707fa1824096815f0b52188431e88b720ae1a2c5d543fd8c1208b4096815f0b52188431e88b90ff240241c684da82bf08740af43978c7204b4490422d845a08741fe83970c1218842d4863f11721fe496189de872f31e41cb92c292774b0c55547df877e072400d830d29cd0ff61fe87c5218208742dac6390b690ff61168609043a482449d86210b5218fc45c87f912a50c2631c83fc845b08b44c683090fbd26de9e1860d278910061508400861320cc10e8995136e07e41ef87c51b220c2489f4911aa2e4d1c48849b7812607244dc8195136d26e65438197136f1f1476049ab891e141a4c6c21d241226324cdc2eb00f2460ca19498d9276182431085a90c7e22e43fc931d0a330e2c60b422d8c1208744c6830d045a20cc80f8a0d097200bc6bc8a890b52252c8048d8911722a641c68d550ff24dc4a708adc8973407c17c8d78845b48244c6830d078a182410e85190c4216a431f88b711721fe444c822d156a12e416d8add151243e445582b1050606fc0c29458845b18242d486210c7e22e444c87f9116e0f1411690f911560a0c12d84b9071630b212dc30d0ec6266c19e422d8c1216a4310863f117222643fc88b7078a0f9410e84b913561d8ca7087130e1a08b48d68165252e427c8fb825b21f5268ea7082af134526ae5e982db1965268ea708d790551266e0c2817d037e1e5c88148ab878a43e414183e5061a07e4a16823b047208940df93a91156440a1cbc7f9072e34d24c6d20913a112e628a9371080605bc25c493b9486338248bc7c526bd23de14389ee91cf0ea41cf833890071beca708d028bc74b0c5524535a03e2f0a25cc535072212e20afc0930d260a940af4341939a22f210cc11b297a086216dc3d72011087610e82db068200d45958a7725f62db21a0c60b05b608742f18b5d06820edcacb8b03023646d45a983cd11ce42ba16dc3890bc60b6c01a821d15b231cc97d8d2a8f0322447f6460596d6336a16dc341043a178c16d811b071246d41bb8cfe85b70d0410e85e305b623dc48b85e3043a18943c0860b0c091e0645b88c31ffe218c401891b0f0123de1a0821d0bc623dc16dc9d705b6245e1c48bce85b7182c30288b711723ffc3fc89dd18e60ef44d98b6b040634b466d81670ec6538418683c7067a) (ReplayFast.packedGroup 6 0x14fc13543fb87f6466a1bfd2090a710c6e18d831f807a482463d431b863600f49048bd686370c6c18f837f255a00f461881d10f6e0924a3b437fa4120dfa365c60f061a46c419b81670e9a35ba1e1ced1218e3b3a18dc31b17820e045c9431b8786497c29c41b78b8a146c1268633063624d43b98759036d14e601e851799c60e0461843c386fe0f0c3e283df0a72145c36593fd031e1b641188ecf0e2251fa1bfc03d0dd632da18fc31f16620e2c600431f8da20c7c5158b0a863f1bf418f8633064e497c28b431f86fe1b4437e831f0f8a430493587d3131a1ec218fc7c5218211345ac8b7d0c3a0c7c4e646fd86e61b461bf83c7061a4f4cab889b725161f7c17d95351ab646bc00b800b2a7d0dfe1bf8b31070631821bfc37f169e0e2c60d437f807a210c1e187c527fa1b44585837f17251b461c187c514361b4458f46eb9ad234da368c2fb1e99145e37e8516898b13143c5870b0e221d6411482c8807b00f4375803d0da22864643837d04923182368c03d0dd600f4a358c53079e0edca088ba512e60fba315c7632985179630e8763030a108488c403d871200f229cca251781145e5f1894f197d0a2605385010299092630e830d102a0f1c1f48761051100f601e82492ba2282a262d3990f1619f43af872905910a5e31b870b0e2228bc128913f04521e648d64249807a0a5c26295ed0492498c9fa44c587da2d0c58583cf27ce21644208b79065e03ec8da837286170c2c28b4297807a0fb43db8249052e502430e83c7076e265ca088bb117de2fb413e860f0a2a1684458885b0ff220e444c8203040a059c064929723621d34117853329de102437d84e70c024f747a34297807a2d0c58583cf11620a5c42c43438e160a3214bc84106862d0a10bd171042d092614b8905007a50445d883b707da1edc458885b10be23643fc8bb117822fa412493930e462fb426285218a023f9436b8bda898b032426286fb052a28da262c4c50e610d0e5bc872313b10b3627184e5084212bc01342498ff255ac0ff85e5068506dea618946807b00f41f687b7036e09240adc2cd0e161c4449a82930eb6056a166c61d2aaa4e6425e87610e520c6a124c249052d09363af87fc849318743da877b0e4e1ca451a830d03d609342908711126906960b581a4836f06dc1b88a28836f00f40db9263143506de1e893e710b221043da871b0ef6286c0db853904fa0b34124835e8bbf043c391940510424412144c75b0da208a484f828904ae07aa01ec03d28110eae1e8880e852f0fb466b4233931e18743938729109208a411981c50a3a43cc3d980650abe0eac267403d8bbe0fb43db83b707ca28d41e3830d088a4e543ad803d04521b44144835b04ae059201ec3d1007a06449f388591ffe18aa01ec4450ec60f1c8d8822f061a4e541f283d10c3a519c8fb8779109228bc11284ad23f209ec1d693e7007a216c50d81f31072175414b80c927c518ae315820e84bb0c341e383e5298a519c005825c8c5718a43158d4e8da3187442482890449131636884c52b511b2e6098d691881177e1e883b70d9628ec9f3820902ce0f4442c885b1ffe1fe42ef8203041e183c68f8183147128ee1f686cb19ad28e61b88d1c8fa728e49c28a288d971b2c1e38a348f6333246b48d4c8d970f449f383ed0f6e059c1e883b710b2216c42f8fff0ff223642ef820f032228d436582030c1e2df4a7086fb0fa51b2e1f2861d030605e4a3391f70d961dd44248a2f0a4a1eac12687b1095a3f8a51ccccb1ad2353a51ac37d274528be38587110449177e2ef820294570ddc5e54a29995635a468d4a25993a35a467c4a238e2212f250dcb791ad22d0a50cc3ed096a0e243db4a1790921ef2509d4a921325012508c0a728350e8e1d182f187520c441784a0983da16140fb497390b23ffca7f47b78f6e34c41c38c3c929f35a46a448d580c63d7210cc2f9050208623dbc44d0f6e282446a423b87920a0415d903507d2507411d894f0e521c9c4b985f50499234e167884111a640ba504ca092779283e07d810f23362f5a504d411047a2f5c65b8d370e4618ac087927720ae234c8178c3093eb495493f8a2086d30c341e48779044a07ac1b448d598f61c1c4fa86111a6e4aa444288d524fa30c2371d43f0a7a50e210cc6e307ce0862503c09b004d27ee31b83eb29f51ede50389fb281208f61f482f905020f2400881191af21edc852823d04ae1ca419549fba8121134a088a0913f62ec2504ca0914170e1c5c94a09824227da4d3c3e5213e47dc4d387c0940f281c4eb9400940f0d3c6464a058f9e36d24ffc17902fe009a4fec6e51ddd164e0c880fb0b261ebc94c49fb93ee04844fcc387182527de1c38c408dfb1bf486289d719891bf6646812118a5023e3e787e7011d1bae1b88c6e894f0cec3cc938e84ff129c38e86fd04fe1baa4fac0dd18f527c69a386990dbd1a3628a85a10d1911e6372847893db288493f925693d7037459649df8472009a4eec62725bd27668cd80fb22091dfe3df87bd22e21b0c9b2877f0af24c7a4dec3c704a51d1631589bc889b1d1422689d92bca29fa4ecc745089a2dcc5bc89d7132a2cc24ebc6110e0e037467992c2939b280c5bf43638ef60d8a4e2c2f9206921462d095068e8b11343a28a7f01062d3c1be8b648e8b11345b287452ba22d0c5bc83cf0e46)) (q (ReplayFast.packedGroup 6 0x2cd431183cd040d0dbe1c48b3e800b18d40fc800529c2132ca5b431d86de252c45c87f9063a3fa21b7c36f1951148e305863f2702188c661431d82de0dbc653428399822cf212dc60b117223a459e836f19490836184820d0c6e0fac779919b022627fc158822b034e27ec12d80e10472129a12dc3b70c16096c10682b12336044c11580a10c6e0fac77989ff2bda0f3c14190ad0c42188c64590c51a8d0a0e2cd81f684b7083415881a70c6e0fac30e919b022608ac0509411119257b41e7860b076e096c38b823929c2163c4f88e13062a148a12dc3b7041a0ac40d3863707d63bcc074919b022608ac0509411119257b41e783ed12ce070617f81530a021b94a8b94aa800b0f1c31b83eb03f21d8ca70898f296e1664a6180050e1612bc0c288e105260702106c3cf063a087426385ed041a088c103420d83f20f1c7a384c7043a3d2410688ab0506096a2f6c4c7043a1dec3b986210bd91dee263821d0b4e17b61b88b56863b0c742f687730712088a3b9c3cf040d17b61db860b0b7a088c1fc431d879e04c40de831d040e188c2f645998c3a166218ec131076e182c2de85bb063a216c43087f9112608140648fed0b361f445b3876310691bae45591b08bdb0fb41c489a2841b08742d394af212a2dc20ded0310ec605643b083c70c3e18dc1f5820d037a4ea20acc71701d621d415885df02b247420dec0eb0e2e40c41e381f9271e100411c83f7037a0a0c36281c08b331d8ca70851b099e416a179d4b7095a0bca2c7c501022e1e5c07488548a4742b47098c42844718842f640058c6e07e4a5b84af095a146c1118293100a01644da81850009125639188570e650886141903c838308840e085990a461e5a184c49506122ac42c78c49054a169c31080350c6e07e431c860b076e4e0445b88b90ff2136c7f4954d06e232540b380c9192218748188717192e085c8578389072a2ccc0d7910301f63114413808103ee152c64c8525207627722a5c5d10a95163e24a830915624bec64b4309892a0c2437583b70c160fac55c8623215e4fec2c746eb892a0c241c48a6e8613125437582a524d20e1c45c88990ff222dc2d3860b288e3fa4aa6837102ce03246068c0b0c160a94310861d20621c5c3a6876306121454299840909ce128c4ee83950e210c261848ca68dd71bac1c38bf08dd70fb430592fb1fea4be440e86210dd51bf68cd80fb2c05125624a86fd0c160edc3bd8ac48dfb12541db86fd123e0a9443085a711264e0224ac495102a1dca3efc7230ede582a3b9c773079e20fc10386230fbe2aa241fc83f0f0a498c1b8889a8ef7188c1fc47738ef60fb418183c703f21dcc77683eb0c6e0d74158919b278a43e406193c30afe187410e477390e246743b9821c907f0fb440f482186e22a5a40fc5a7005d125624a88158fa60a92407c6392182175c7a48fd08ef700d4398c1f90e6112563bd8495079e0fb43c2802f0ffb18843d944958c1612542d987b18f62190a24ac4951fee32223efc9890c851dee1f6877b043a00bc3e9c6210f6f0f3c3d9c5a7040d1dee3b9860b0ef61ec646188630f170edc48f477b9fda22823b9c3c703f20fac31b82b106ba466c9e290f9018652dc9e1431d91620e2418e473d8c721e542ed8f2a8e630fac31b83fd87fa0ac237ec60b076e3fdc48f886111261bf2388c60b1c791bf67f68c5c8dd704c40174047808e01040a546d18c321cf233bcecd256a28da20fc4e32146107c33b45fb8376390a2fac00f0016073a2efc141233506ee0dd89b883b73a9474e81db1bc51686722952b08b238ea2bac04f0855028e0069354813b028c04e802688034e3c200883e82b30564873453fa5964eec0a6424b81ce4eba01ec24b132a00f229cc5f50bf6285c9a8424b849607449e942cfaa5226fa148c9850c0509ee0f881ed014e1752125c539052200f4818861d01d61c5c1e489c526da1f145b28d37196e1c8c13d8d070a7e538469d8c310c1e092c36c857517ae07e41f58637119257b41588a0f13e234f411b82cf1b52189c28a84a3244115d61258723021e234a29fc03d26da1f1466b827b807a4db43e283c90e2e03ac4e28cb70c3a34dc391903128220f945eb853f132e1d6c3b08c310db215d4893827b256d15d61f285fb13e2269c3d78dda8a7f00f49b687c50a2d14e601e89950f6d148617e92a085230a44a04437f8006477a148c29107da50449e94291807a0a441bf9031007a08f4290853f161514863da926313d214e2148c37f007a08f4818874d0e2e0edc2ba8bef17622fa41e783ef10b6217c44c88d9052214845ed91d10812105c5f685a10a2a43a22bac03d047a27e44fb82d1a166043c40f8fff108a216439182d08a7f0f441db8b79168640048594539a622482c395437f87da1eda189c2ef20f905ee189817b25010dce05385d103ed0c7e1ea85de863716ac2ba41c3877a1c1c06e889d20b24aaa01ec31f241200f41bf831b03860ef40e887b7078e07e4af6863707d65744a08919b0c3e34dc69e8cb71a0e03ec391876f04fa0f4c0098feb0f5e4edc6c99227075d070e01e837f0636574465b90c51a62070c1b9426b8f5e554c11441c3807a18741f5863716ca0f1c0fc90f9061a4f7415882170c06070c0dc85251a7a1d8ca70898f0b5e1c2c5178165051a4ea49a3800d0d8e30c417f8243067a) (ReplayFast.packedGroup 6 0x3bb44d281271d0218ac014cb0710e203fc3e84005896a049c2878e8108a2124423b848f090637fc7748eef1dce015c35780308003001409a8029000205641cb8c9282b305641ee8ffb05fa0fea0acc3eb0c6e3bcc8cd811313fe57b465a85a728be327c3b7862105620644658860b0c7622dc44f93290ae60c6c6598513195a1d8c30d85d10ab504d60008029000a04d4601941106ea324209ad209156a06f465780d50c12056415286210b4e4dfc45c87f9026a08020acc159189906f63378159189a0a9481886e10e9a32cc29b813582ce04d40afcc9f06ea301a0acc6fd15690016000802906ba0014599815f000200a41ae80050cde324a002c00524120b9a002c66f0c3a2cdc2de863907d618dc0028c4d037a1b8465985d7180e27c40ac816f0db23aba002cb370c16001465a956f117222f43fc88d9136632cca7086fb24fa301a002c60b000a32c429a8cb286bb00041ae8b3307e6057e0af8c9487e719bc1f943fd8a1a203a1f9c00100522ad46498b370b7a0fcc017862125fe1cc462643f3966e2ad4ac388b90ff200d49868c4c85cf2cdc0af8cae820329bc97f8b20800300a4000810105ce0e5e3e289fa85cf0ac40c8919b01f65044af68ce1199a337431085a70ede1c8c305960a82034824080425b894657d2080c0010052025628c8b4680ab182c3108641117a23642d387f7116e415c0808723113a528c12d902f0e6a1ccc27c902701a2015404a868709560b9a142c749062d09c662b92fb19b907660ef81d91d4103862198fb8804737e40ea8dec800300a401180012412038211cc007233e4ea2070c2b12336044c11583eb0c6e3bcc4ff81a7260609c41e280e10472129c1424271a8be0fac981919b01f623241588113045618dc77989ff014206440fb859b0c160bfc26589110c4630bc3ef8c1c80034824000402b8c7622f446c95be800300ac0148023000257b401786210b4e538437d937f117a23646ae927d0e4630aa09ac3c50dd50006af6802f0c42517c0008acb15ba1dbc95788b7113e130499440018c16169c3109381116e227c13885a7270222f446c87f7116e415c310828f03a204d497880d509961c8c6ae854f205e1cd481384ab0daa0004173c8cd0e1109c607d810122063404699819129d500ae01583eb07e500ae01180292bda00bc310945f0056538437d860b0b4e09c424a8ada84e3092c1fe402b805e0744a8a82e70c1618840158aa515962b6c1e9876f0c7622dc420889f065e5224953402b8c1618841fe8ec911d2040412d87231376318c97888b700561dbc0659057072e409c0ce837504e10ff697c8c7486872b6c46d8c7485cf2b744a48d32804700a41ae82e7122e008a179c63707d6455429193a880470b9c0de919b01f6008c1118b5f16c6169c391830911ba08de8178b1480470b9c0de82b10c6e0fac0fc86390b7a131c818861d0e2e03ac3b08763046e434c2eb84ad02b20bcc18688ab044a0af446b802308010bce17381bd098e40c43b180eb02b20bca173d20907fa0d0c11182b10322466c08980fb0c6e0fac0fc8b5f164e2d8c30585a703861c8c5ae863b078e17b445b8f470bd60b9ca2243fd868618dc10e8327026208748cd80fb16be2c9c5a8862307a61c8c1978005108e52d4184434387fa131c8cd8113056218dc1f581f90dd20f1c2f694e106863d1a374c3fd098e466c08982b10c6e0fac0fc83c70c3a17b4186821703720e64a3d45ed8c3a0f1c77981f91abe25ac9ee89ac87fb0ff4337821c87fb04c410e8005296a182c4af862306ee18fc44883fc880338548dc8c2c837b06f410e42f38c72175ca5a83eb0c6e131c818876121a61c5c0fc88c908021ba445340b98c6e0fac0fc80f9227e0bcc05c43fd98c626cc681435d86ba18dc1f581f9060200d41fe45998b3653043ca454f8a9e2234474454f820213e229ac78113650f6629a86f507b1148e9a39166872f22dc45c889f0ff24ca41cb930d19110e5e08085ea86bb00a431b83eb03f2466c1588ef306ba4f14622839701860c0c1e38f4703960874a5b861d296a50f2142c3eb03f203e489f93650d860a142a74397806a0e5a265cc2b06ea340221bd1c91bf50dbe2d39538863b167497f4309912622247fe863a84b704047a888e884971c8c6ae40298052092c12d941106e2324212dc02904962ccc1c28c02849700a41259411025e24c2125c029025e08361c48b4a825f188c486402986120834014812f28be07061b8892a825f0874263828316822cec9c088b90ff21df47f48371078a059c3758b34805304bca2f86390c3a0fac31b95ed23360ac44648113034e08ac050825b00521c5c125823913e2163c2ef8e130ea6175475b8c08805304bca2f88c92336044c158822b0142096c014863707d63bcc0d380e9032257b41db860b03a204b41f681c10a4622dc45c889f0ff208147f48371195232944e98c4b194e28b41c380cd02d610dc8158a051bf9096e31b83eb28aa10843a986e51016244c604412f8c160edc12d82830a4622e43fc82051fd20dc40648167025e0dbc38b831d11564e3a18ec31d16690dbe30e83c70c6e07e41b782171e8e0ac49ee81b928f504be1e383eb03f21d8ca7090310e160dbc1868f47067a0a34006812e86df0e2459a42838b7a169c5a0425b826200141b785b304b61fe47f494a10506))) (q (q (ReplayFast.packedGroup 6 0xa4795407f8ac616042c28f131d8220a435c807e88d3113c3e28306889f0c640cb863902b6113a0c2c185047e546214ec3c7053a0eba21cd1cd1171103e71887c91f5e27ccae64401898e087417382c9069e2cba0ecce071e46118c77f402383b2008a054c0a906a251ba0eac1d50cc50ffe4f58b6c86f3254ca5c435387ce07e41d4835507e50bde58c92c316190aa61de860b04050a761e382a909d1072e8cd8319032e0de416e81cb023618e428684c7023e03ec1a9856307ce07e417b829d060d0bde17b83dd03c61e6c915865e86f3072c18c81972336046c31c949a861f18e42eb837883970d4c2b18319032e466c158811f023a0f1c1f381f90c1a09246af81cb061e2704a7343f387520c4411482ec871f18e422741eb87ce07e486f81eb06710d361d4834c86a70c640cb95d10c720a941c7821d01261a4c07a8811218211a41a943df85d2515c9ea438f8cde0e3a1eeca6b2c062c321ecc2f905020f1499d43b980f608e21cbc28720790e3e1c783192ba2065a1c7c38f005d0e4628d94de871f0c640cb815b04390d7621c9384832f0c8c2b1835d032d0e161ef83bf0c3a1f1429c92cf07b228bc3dd42db95fe4e145a8419780020a9c19181970fa6182c57f828d8d6e2d7a0cbc19706460a9c00084c70dc240c43a6828d0c160b6a146c60b0c7a22e43fc8899051a0e14a508b8e851b524c5e9419780020c8c153819705fe0a3417f856303920f5c310838f1d6a068c3d98b50871f065475a419780020c8c0cb82ff051b0f9418683c70ac618e42278d7929c23d1c378828d002a00740e3838f145e0aa21c7ceb50026214c2b691e51dd1065e15380010646158c0e4838f032e0bfc75a438f8c421edc57f41978c4216a43b9819686c7246c592435d8f8a43042da414f82a2053c04d80e886474824015431b8142281a173c4c716e108062d98aaa838316cc5d0402b854e00ac10082e702ae0f5c31281c10c160e241db904307de216442d8fff0ff208447f3954d020604240aa80330636149c0bb87ff14b21f2a18dc5b31a9507060e082e78c161adc69a42c9898e2d8a100c02b2c2208020e0c3d703810806153802b05920b9c15340db81b605cc100430b91963482173c21d0c161adc17342c98c160b2435b84810f0a1f8a164c60b0c4a18fc45e88d9020a0b2469994e10c561beca1f8d22859304141648b5f05cf498c26542c98c66182c312863f11721fe445b884107ae3d8c0c893712b060e3c680830d06c5041697990b280570004153802b17aa04bc5f3402b80020a9c01581050f0a1ec42d9812f17c900ae00082a7020a1e143b3802a820b087408286e1160e00ac097898a8057182c4bb8bd100562e22082c21d05920414430889305ce18ac4d4864285cf2c1c32142c995fe2e642de83bd13924dc45e994e10df6092c5e8425b96c60e1c58e4105879e4f9c1c48af682030edc30583d10c4a16cc957825b25d63d8c45c810b020a0dc43fc810104090a9e00282a72412324a153c001000a58445d34111814e044212dc60b07a2189445b88b91ffe1fe47f382111fd255340b9816b005900169048004834b27fc0fb4159877a55ac0668101840600cc0d24005800a056408085a702be16cc663899706e232a20afc5a7196904060008159037a18940af810083831894103415f87a2081a080c00503820f1c3128001196a182c9c088b7117222f445d8fff113e1fe441c889911b21f749c28c9f061a265c1f28cb30a2a057c12d8caf180e1b64080825d04821cbca16836923ee0644658829f09e228b2080ccb519661454425810084bb1fe425d84b7040a0e443f6425b8c3a40c438b80eb0e9a301c29986d908121e4c27387690bf2269a0afc005193e265c659860b078e1894626815f077a55ac10186cb0192059c11792970e9a14cc204861d0c4a09741c983950532096c8d9425d82ce3d8c0c8825c83830014b0881c08507068c4bc41c1805e0f1c3128ab524d222dc45c8fff0ff24e1464f830d038232bc0af948d01aa0c140b38d79066a3d1c1538e5e838300bc4cb8cb30a2a181c55a92691172226497f8c4d20621d341828c070a6e14cc36c81670a5e3bac8f78eee837b2eac1c38b8282bf32bc1908c4c82b3001493181c1000a498c0af41358dae50fc39a86ff0e0a1c7c18587f0817b16a409a4005800a06f464d8005166600045d380bd192216f419181590c3a1f1427e92cf0df61a7c3858a51059106f60028b3306461fa40acc00516660e246494135826a20da002d209000904d640c88e8817b06542de8604806313bc4ee40058002001401882e7098e17a2018c0bd0dc200c44ad838926a62be205ec2ff017904065d58cb3196a18943038a312276214205ec10129c21c2c6bc80bd2c22264205ec3c717562cdc2de860b2b06327c7a380bd276e0a340a7814b001a005428080ae820300c432188b71172230c7ff87f910c604d44c88fe707fe040209acb37189a26cc659410192362c82018c5bd132500161828001000a00c437082e7098e2cec57c83b914dd00c631c8035089d00160008005020218e41818563089e0f1c3b194e100623bd2080c563050500c631c83030ac6113c29386211dda04042ed84c708a212d420b898f0e163b9c348840f10d6238c3ab87390ed6059400986bd0f1a3bba002c02f06063bac10e8639000a) (ReplayFast.packedGroup 6 0x24c0da938512362b2a0e0c02900d20f1c0bf80ef2a4d04de0148069078e05fc09b81c10b6607d40fbc62525f107d604081cf246232220e0c13700d2020407781c101a63fbc9864137826e07d431292fe83eb04dc01483c70c8622f43fb88b71ffe01a40bf81f529760dd45fd41f58102521c63441b5805e4e0431288b71ffe4e140be83871c3d04de0348081036a034c09b41b581de2e041c38b99036a0dd45cb41cf8b6631aa0dac02900d20efc0bfc30d047e53620bccc63106231d2098c3d503460a0c2f08f6280f303fc472407391f209cc4bf8f5480d304c4077802907d207d40fb901502f205fc1e39209060e08fc03480790c6606d4405837906ae463a034c30701de18e4034815b293501a60c881cf2abe01cc86b94f300d108fe18690fd04b627fa03cc1cf047e01e421b4131805203bc1368287078e18e490483070262098c13286e505390996014817f0c72099424791c90bce3812132d11728f24f9490e905100ea2852131c3e903da09ac16a8633036a0994405872904c50b561f485f5047e5314a6b914307e50a1e3c2818329c21d8c0f6833b0bea4af2135c3e903da28241ab85f5279e0fcca624131a41200a4136859b0c8622e43fc813103da059c13541318052166c32188b71ffe482413680ef0c72064403485cb02b6160c372850f0262551c40440698c8622dc44f8fff0c7200bc18a82870c0e4ca4034876f1fce2e1a14ec50f030909b6014830d21fa0f1c12d89ff088a1d6c904826c850f2a7497f8bfc84db0c3401490fd04b627fc9ca83e1060e35e44f7896904ae1de48c8426b855205f212dc1fd11ed08fe88b947900f2073c131800f23a904c65c58fe7184d03beae8802902624efc077919b023a27fc1e3823f078e04749df83e707be536418389c107e6010c3b0833a834b07a41584131805204c40d242598a1e07ae2d38f78834b466c08e811f034904c6014919b023e04744ff80ef078e04c40f5833506760c443b0822927520c1c1a941eb80520f1c0f5823f861a0b8a0f5c0ef00520f1c8cd811f023a27fc31b83e70b360f7c183823f0ec2190c86988b92a2e1fe40f5817c847f0f9c0fc88e7067226b411f83f283d74c344108a9882630f1c8cd811f023a27fc1f3813102b61e142e5825901ea2384aa38053047e0f7c18386e507e607ac3bb87290d9d09668e7832c845b24ec57442238c0e249c28a91808397178c56c41858eda3dea0becbf706e22fd20a8c5b318ed03be1fd802980520c640cb817d097200a418c819702fa0be414083f7043a04e4111818502a204e40e580ee830b08740a8813904b505f618c8197005218e40be8185045a407a0c2c13900520a940e581510c4203be305956f116e3ffc16d897101de1c420bec029006a0c640cb8185203e00a431c817d0dc23d246c441858052054431c81cb02720a9401a81c902fa1b847a48ebb2192182c4d192f32a4e565416d415180520c64a4a8196827300a418c8197098e054415285a9006a18e409c901f1b1205f637085d682a30fa4a0e83c505f205446bc809682a30f1414082f901d6031c1ec82bf0a2209b4013413980520c640cb83e9283a131c14081cb0c721b8438b815b0aae07242eb8189222102761548c62805304e4014830d136d00a604e8029043a04e418c81970c723d242eb8d89061a0f1c84189ef07c25394a9a89570ec20a7204ec09d005204e41868319032e0f8426383c702a253843b18d7913de437c143871922f21a8c0c2833d02fa009c12a90cd16322c541a78b0c82a300a410e838e8273072c014809d0802169c263860b0802188409c863f116e230c7ff886305b64e141b1413992e22bfa077c3d107aa2d4204ec02901de0c640cb82fb0f8a0272077c7c50052087431c90c11145027610e863907f901861de94b32ad500a603080290e7a1b9479a809d0b362664a8e86190722146c13c83331c223b5440380ee813b01840148639218221ea014c0610052140479040618052072c18c819700c202741f0830d078e53843b1898f02b601fc3858a2f04d61d7413281650bee17e412b859910a6006c121833d02ce43ec03d86cf0dca0b5406480e38c164bf204ec0610632065c01480c7039618e41f483c729c21d8c4c7815b0e1609ac0e4851f01c626dc1d4831102ca02742ed88ad004e0464a17409d818e140404e811902721794013409d818e027428082f5029a096407440e38396072428f8319032e031c31c81510bb61b9446340c7850e045425780e3018d0546280809d02a2054c08c80e885ab140485c426d82320bc203fc62108dd018603f80611e9101fe18c8197049201fa042c30d07c20f1c86f89ef04ae0b944b482510bee267203fc02900c20c640cb86390bae072c0e48ebb1b120f1c03a82d900fe3c9404282dd05aa41448418e891e160d54278801307b6412a042c6390bae0c3c76e8347029209b40428b1285b318e4224407f87d208a416c93d080eb199c3348a22805300a48608319032e01d40ad85a70d2501d603f830700520184349807f078e263c03a40a98c7224e203ac76329c20c640cb83e9039626dc17883f301f601d48a180a90246090c88b83dd0c8622dc7ff91c507122e2203fd5f30051018618c815b032d00a60e58319032e0b141f48469089e16d44ae915b0c6611449ac82df0f7a3a44772806100fe)) (q (ReplayFast.packedGroup 6 0x32ca042c6212ba200041dd860b28220fe40428ca680ff0fecae8800127261fe442d94112bda22e4493807f0c0e3fb469a4085879a42ba03fc371195222c4636406780ce18844174067aa2a01fc0338d330fbe340a03fcd051a6a0f4c3918309108e0cbc63c4067ab0a2882018c0c7029e046407492a3004d00b638383410c7500963058319004a0c8c2d38031005a538437d8319005201fc01283230c420004002863f117222f446187f911b2218c03388b12a6e2f3ca2a943f179900c618c8029005a265c03f80250002540c018407f86320094191860b0b4e0c64014802d00ce265c012800507ae149c19186210ac60744995863f1ec6040c45b88b91186068c7ff87f910c601fc458809d2ad60364042407f805200b44cb808e80cf57cc016c319004a0c8c2b1800100fe55149c088c310c622e441c87f9116e00b4305800500520f1c080827d077a4b0cab595571162032406c80cd02ce48245e98bcf00ce2f0c18683e5088a46c43a6822f04460a6420486fb026d019e096862100ce2f4209bd0490c020e62080c319004a0c8c3108001000a48243b98b9881df1cb43c9407f8632009419185a700fe0c64012800507ae00b430583230ac600a431c93811ec622e40c887f92aae059c13d407f86320094191856300fe00141eb860b2656043c904856300fe18841038c7481b7227c31085150ade182c06d827f0f9e1f6443987030e42199421d874f0816088a047c319004a0c8c00283d70c163d8c0d1932b021e31a2034c5a72a1100b618c8025064618842b18001000a00b40349545270222e446187f910c6023c97f88b115120e14a9e40698632009419186210ac600141eb806901de0404098c81f040d040613e860b2a2a5424a568ada81df009418040698632009400283d70c160c8c310856300fe54241808207154900b61e38319004a0c8c3108563000200140349545270222e43fc808f005a4bfc544953d0f8a063c37d824b1519023e18c802506460004002802903a22a0c02a8b9e80d3182c31083d700d20d742d392ff2656043c568406987ae158c03f95091ec6068c551402d8c42169c97f8371150d0096016802501de01a401492ad132e549a018d5f3173100b60148025132e00b41e880310052009403492ad0306186c1e3876329c204042cd808f21564f9a080c3e90aba156c90e86a10bee17fc28e9519067a08a43e094d306aa1c6419880c7115a04644e0408f870e05f2016c029004a265c3058069255a0094018802d0c4a190445e88d911721fe445b8fff29c21bec3128527063200a40e883bd040a080c06c80cd010a0f544ed40858422083c02f815502ee1ffc3e58a01034628ca018c0290f0a0092016cc6306ba31e2012c02501de00b401889e117310096012802d005201fc9318031039e0dc40a8407f8b4e1012012c6250c1601fc1e8802480ff1894305863f11761f7445c802d078e00a41f4803118ee01fc63c8a030a2a318c1868249047e4a5c63993950e9a2fdc11186d904ba1e4c1208769010a0d6a03fc6390052056c0168c73011e182c9318c6307aa3d8c312863f116e3ffc10888b90ff231dc45e887f110a01fa047c12d01aa03d473187471cc101fe0cc819100be036c4dd85e300fe2844638407f88da102c1ba808f0952033c25f402d81de00b403f81012a8a0d3c0ad94d4820301fc077802d2a4a092432188b90ff24b0c1c38b8c80ff03bc016807f00621d9a03fc02d0c1603bc014803117a637545e7815b17aa01fcab792ff116e22e43fc956b17a20364066806704922f0a033c89f151214544ba81d10ede529c2b98067086606745e687cf0a02029c3f380911c92358472587af13ba13ac7234031a55a01a2016d611005a189403492ad00625454190815b1a5900c630586250c7e22e43fc92c31a5a056c1248d390262340a016c62525f2189495785b300d205fc30588b90ff2555c0b581672ad6033406c92c311761f7445e887f116e227c95683e90c4a0f1c016839507aa00c428a91b3026e05640c8829f020234aa09bc3950c4a00a495683d5006214548d981d1049228046808101053e068409b87cf08a2029c28087e701223812018cd2f04923412016c8b71ffe189410781910422182c45c87f92aae059cab580cd01b24b0c45d87dd117a236443f8029255a0fa41e3802d14060564018813682b333fc94b91f70e9a1da447a8c288063029c228805f255a074412485011402340400187e5183a024436c8d6100621cd209bc19102ce4ab41e386390baa04dc67f830d29b207ca09bc19102ce4ab41248cfd0d161b5c235808103e500b645b8fff0c4a083c108805f01f6182c45c87f92aae05acab580d901924b0c16281d11a5e28cc0168159026e0a24693417f8c1622e43fc955702d6059cab580d9258622dc7ff802900d24ab431282c524c6056c67f8a1f07aa083c1088191005a04dc18585cb0aa904de45c87f92ad60364aab816b019a067c3eb88bd11b204d2080c20b09da15c2034c02900d204040c194e10ec654cc19d4101826e03bc08088790c4a08042d385b301260c840ad8ae88203482409b860b005201a41e3817f058a07440e081b50ac607d42b186250c7e22e43fc82c500520744961810106e2056c56c410195962b4c484810083eb2a9455588fd020106d630586250c7e230c43188b71ffe) (q (ReplayFast.packedGroup 6 0x315c1c08bf6833305440048065004a063e30586250c7e22e43fc82a902ce55ac06488bd11b221fc45b8fff036e05d40c78381185d063e30586250c7e22e43fc82a902ce55ac064812f025a07440bf8183870230aa0bfc60b0c4a18fc45c87f9055205a4ab580cd01b222f443f810b02fe0e04613417f88661b5c2358381133e2812085c10b03420a7a0bac1b7025e186466c8cdd19c210cc9c286d7199a119c2048c1724fa1cd437d871b2732139ca6e85f90cc105460048137800e00945da83811711040605385010885017e0fe810080135844032800906fa001c012805f079a2ecc4f485a7177d017e1db860b07de21844498fed17750026032807f0c16149c312863f1186218c45c87f907a23d8c97581d1123600241d991148013017c01289af1fd25534019815502ee02dc004413582ce032489b412f8ba2213a08ec00713c102a635b8d3281230a9c35b8cdc80cb04bc003806501222f4c63b89a11a59024630580250122204c3fc8887117202a4312864081532e645e780dd0985024609b815080cb04bc30580650122009466f8d331fda22e43fc888f29fa032408e40918b660196097860b000e009403286250c7e22e43fc809119be223c064811d025e0094305800700ca189431f88b90ff202a409a893c812304bc3058025000e0194312863f11721fe4054812d03a24e4c62b89e7055255ac0b58173019a33740ba8451014e140474c8e430216279404841758c4a18fc45c87f92726336409ac6d70dca3c8a097d61100ff001c1be807e81730a9c0978bba815302e4054860b0b36001c01281350c4a18fc45c87f902b704dc63b8151a726315a09bd2c3055234b40ba8cda826b2e646ea8bce817302e431283d10b36081a05cc0a9000e0df40128b95069e2ee2054c59b0152182c012800700ca189431f88b90ff202e49c980e8823b140403340e9870230b205cc59b0c4a18fc45c87f9004a315cab580c9117a236405c8c170cee0a5493e40b999ba166c312863f11721fe4ab580cd0552337c45e88d90c7214042ea8cd90dae05cc0b589e70dca3a2c39a810b0e361f5c3da8135199901963058bb500ca1fe445c89770c7502a61be859b26a6001c03fc025070e2e12033cc77185a08c433b4065a7262f4a029c41d0aba491c029400787f602a403283eb00fe019c0fc8007233606c428d86f906ce14b430d95ce8153019c05480b9083a093a060c4b11a5502e603380652336001c28d86b4800f01fc00386390a1a019409b85a71e2902a6033807f00ca001c31c850d2336047408f8215117e04dc18381ea80cb019c31c807f000e1744284891900ce186c2e285d12336001c03f8065015203e442486c30e4e0ba41ce867d0e324dd49e740a980ce01fc003919b0ba218dc032811d0c3618e428481f90f5e02a429d8603096619a4377903f060e3df2054c0670b8a466c08f823900fe00942e29411279e0542032c6390a124ea43948727241a07143728f80800f0fec033806501d2019c03f8137004a18e400383030152060c20b80c1220631141b39101017228bca1b9049049a12b411240b987d607e405c815b0f3a05fa060c1af23f6534c9e780c0830718e412c40a98ba2143c77540078562060c074800700ce18641f5863703f206bc0d681a729a64f3c08085fd046a4d1c0548417093a466c08e82c68153060c03f81370b4e02a20c1c0e900ce01fc01282b12336047400381af04564f3c210815082ff562c3d0943682fb50dc832415ba9a6525c7104159835e487a060c61907d618dc0fc87d5278a08d436180c101f1054631c81a50ba2143c81f88092b45053e81f880881d3019c03f80250c7203a2080c6190c0612bc36840e9a27e4ea41f58637056250440d380e9278a45c418b80c081d344fc9d48619049e1ca439381810842071411993ad0abe1e84287894080cb171428d86350362164489986c903f252dc25681c52986562c35a84cf28920e6c03240c1895e07e480394150182165c612407f8202466c07d95d12822019c03f80e9195234646368623025e070c682866f1a290406080941101d2053c1fd862102a21edc63141518c42169c3b9883d19fd053e07495d1020250446258ca5149a328a080d4110562069c31095d1233603a4080890d0c160fec31080fb1a02169c391863b061222dc46e90570e66409c37d858f19f90406000866f06fa327a074d5d106d6000203fd309022e044c10a81b10b8a155403f409d995e32c406e89ce80ff146c4a2406780fe040403383fb18ed019e033807f0202053c04e8137271a03a204ec06700fe040404e814f87f62b72080c07f00ce0094080814f070e2ff20a7d2fb06fa33d2080c02512450276310893280ff019c03f81010d1e0272080c1010d1e0002080c07f0362019c8cd810106fa0edc07d96030c0e009462e8623215e0f342068c54820306c41be802506e2103455e407f80ce040409b8621124e22e43fc939307f601fa09bc3fb005d04060808067004a0fb401786210b3a249c45c87f927264bfc452410180ce0094049892711721fe408083fb123904060338093124e22e43fc8025272624b2074d2fb1a650276012938d011f09c455f407f804a00bc55f831d18ad019e1fd95d100fe57b403380859a96331c0978d3880cf182c03f919b0562064407d95d1000257b4a08808500ce) (ReplayFast.packedGroup 6 0xcc5da80b786d62f0a019c37106fa2eca001c60b020e0434048812d0c1616ec312863f11721fe4ab6888f00661a3c45d87dd117a236443f88b71ffe04dc06786b707ae289c699932b1ec627a405b810900061f6c0b887ef01be09fc0af40cf8c1616ec312863f11721fe4ab68169111e00cc06488bd10fe22dc82b8fff000e07444ea8cb100d61b5c4f487db0866042c233846b0812033c65787172092128c1c084f5016e2812067c1690066033c1c08a04821b182c2dd813a820f001c03385bb0c160744096819d175625d45da868f0dae2f4c32189e9116e22e445e8bd117aa415c3fc887f11b21c8c219888f2ada40bc833846b006605a4083810d140906762dd83b706fa0a9c1e7896680cf18e48cd82b12bda1d4ca0881130456019c28382f31251019e8cd8113056208ac05087172062019c4a184210cfe47bc4894199a8e2052a0adc2f907d2056ca0e823b13c61c4c1d18d792035017e02f86d0832f0874164418f8c320b320bfd211059d05ee1f092dc82f3087417341758c1e524a0b1c59b0375056e07383d882ab158c1914151874214e209cc3c10a41021e0fc8086826f0a3c003413583a204e2097c319032d048e18c8322823b058c14240e581ca0882002c319000904560e884c6820304b42ee40e187520d52066c1fb0fd503062418344813b188421f408f8f860d2a03fc0070e2e03ac30e83c9138a40c4a08919b0562019c4648113022e069c11582cd042a108405085df02fa47bca8b893e80cf482c1f593112bda504431b872b21161f02029c219000100c631284390c7d001e9048006801333841ae8ccc800f182c03f800901f6001c0128977026a00c447286412a760e541ea88b71172415c3fc80c102b6014c6398c63094a13ec4f487ed0ad631e2029c02500fe00c409a860b001203ec472838d000e25dc32088b90ff20814033815b0406059c06480c1110a0f5c1ea8101025a074404e92c3022a046467f806513d2009c69780a10b4e05fc2e8805280cf336c06e8c56806301fc01880670012001c0919101024e03ec30583430c3a04d40e88fed11ca22e41c687f9040a080c0b39393011e06dc06693ad082e17443af875902fa156411487990bee4b62066c60b01f60d0c01780670c72143c1b780cd18e210cc36b8f0923ea3c5a066d2fb02fd023e56e80d318ed019e012808e8063187409a807f000e25dc305800901f600944728641071a22e43fc8205040603240b380310a0204bc03380cd18ad019e280939300cd0336305800901f623941c6807f000e25dc32088b90ff208140668203006654ec0aa80c9117a236445b905703220f541ca802513ce337466f8ccd0b660384670863312b103863058025021627743eb84a3105613842728409048e1bec1118ecd24fa0ca2035c2a7272632ca018c07f033a04d4305800901f623941c6807f000e25dc32088b90ff2080c0b38205019222f446c887f116e3ffc1eb812d004a00c403580e1035a0662070c1b706de063a035c09119b216ec0ba4031826a182c00480fb11ca0e3403f800712ee190445c87f90406059c10280c9004a24f401893930dae0474033403181f623941ea8091199a046436b811d01c21ed403582e10061038666f85b119ba18e4670907f0baa038209ac07f026d04760a089fc80ff002403f80fb0c16543a032c1a902f50026003800900ca0474080c9770c16190445c87f903964ba406c8a5f18e50366012827080cb001c31c8009004a0474305806501b22a9462b8c7502f20fc47f680ff0776313445c8e872a761fe42878191272608141018c770192059c2e8817b072e0b1c0f740d9800e25dc08083bd000e019430584b503a2009497d8abf121e35a47f68ab511721fe49c9956b04062b7406680d9036e024c2d3810b02e221bc09a8451082e17442088efe826b4bec2d3817e823b0024b088007004a047409a837d177504d697d837d1509040697c8ada80cb2e645e892fb15110026032813502a200240808c73189a048463a415fa87e1b5c25d84670ada10d43a88792820318941908caf1ad234aa032c13502a200240328c4d0c161adc63a4065834204d40a8800900ca166c2d381a3020234d46b4815e835b16ec65641a38b7632b46b48d22834312d409a8151001204b40d086250c1618fc45c87f9004a26ec62b8c4d111e55b41eb803326563d8c081837e83430544312860b0c7e22e43fc8065026a00240968025055255ac0b380c9025e182c04881998c4a182c31f88b90ff20aa40b388bb0fba22dc7ff861903a206643ed85c50a3627a42ad874d03420f5c0828f631a46340436b834883430dac64f41998c16189431f88b90ff255ac06682a911761f7445e88d903320f5c08287212656289c69181090dae05c439a87370e3a1c143a886650ed61e4a0ccc17f196104d60cc860b02a218940048065004a04d40d08c7318ae4e2c1dd88b90ff2080c0b385a70b7631e418589e92ad2468c0c888228343189419085a71a5e27a467f860b0c4a19048d188b9032216ec3fc8d210552067e0b38822826b0664305800900ca009409a8c57077631d47f688b90ff2081410180c902ce04bc2dd8c70826b066400480650b36182c0db836f082e14042d38d351fda22e43fc82a9026a55aa0ccc199001200940ce8dd519b637541c08c28833300240cc819d804a))))) (q (q (q (ReplayFast.packedGroup 6 0xd40038b2715fe07dc53a4049a412012405cc68f01d102de00392ff164d01263058049241200bc05a85a70c7255bc45b88b91ffe1fe405b82db07764ba4ab68205164e059c06483c90e2e08cc612898f273217e412840b78c72001c38b9031077655b410281670192152c612817d09923c5205ad20907022a62024d209009200d40038b2715fe29d459b8625104901ae48e8adc8093482401785a70632182cab780b5009201aa05ac127241200bc2d386392ade22dc7ff80b501fa3a24080850f0ba22bfc1468b36816b23ec54440a98c4203fc03c809d094a13ec1ca856b0fd9025e5b0880116c502460708330810b0354639407f8c124c5cb0488e880ef466c35380b480d70c64336875517a5014e4578602809322e402487f919ba4e4c6994049916e22e47ff87f9216601aa019d07320fe00b603b814a80571c5c8e840118b4e004433783190ac6000c31c837d16be182c9c0868f117222f45b087f911b2223cab680c902ce00b459b84070236440c063802a805b000c008866f009100ae14b86b1037e06e4210818f02fa14042ed4011800600a400887c50056189410e8115005a05e45a6868f06422dec597861b00662ddc4b68b40805b000c305802b022a014c0168b3b0d6e2db2029d25f002100b608a80030c1655bc45e88d911721fe4014802b005a0bdc4e38b21164604841ff888e805b000c015801105fa045401487c50b4e00b40298b10805b1f1408a802d02422c6c029c6390db23e147c689ab1f2900b61c08b0e8023000c08a801116ba00ac3128209032e4e2c45b8fff05b6014c59b823d164e18242d3802d1629014e001811500222d74015896d16bd0046029802b07a2000c0148625043a04541be8b49169a18249c583b511ca22dc59180fb1ffe00449c28b4480a700ac0018029022a0df41538b4912da2d2a015d209000604540158aff00060454014837d15f500ae0018029043a04540fc805307ce046c03f8b4716920d3c59182f9005501fe08d83e70006087408a837d16ba065c3108321164e004404382f9069a440a015c02b2205014e08a800300a60022033c3811629014e001860b022a0df40cb80030c42190445e88d9166e2d7c024c723046d00ae140801113350026097800115f500169c58bb88007001c002800305f24a2a001c02b000e001414080030c160f241f4815b047a014c0338ccd00120f548d186330b960124220859311c9019e015860b0c4a0014003800305f20a041fb80530c8222e444287f9047a056c1e4868f111e55b406481671af2271404b86fb023a0dac6808cff1a064a342e8861b08121562029c007000a08f40ad837d070e193a015c007000a0be49458007000a0864029802b02b62ed2029c37d000e001410c823d016d00ce11e83e907920a040a887ab0f52025c095871312ca24dc195402b800a001c10c823d2a4900160038995000a0a9c01583d70c4a000c053860b000e00cc09185a706ba55bc9958f63040e22dc45c88bd11760424081810f0322066c5138d0118561fe446c87dd07ca265c36c91f701521da406d87930cea34aa019c2a70c1600cc2cd809107ae0edc1f7904310b2059c7ff8fe7032207ca019c3d70c4a182c995810f040e3372015c007132a0014153800700a6182c03382a7000e014c3e98123017100160038995000a00ac1eb860b2c22239408781828057001c4ca80050d1e00acb088cb28057000c002860b005658446588cb51fda27a445c8c9f0ff2468cab68191033d00ae1dd860b0b4e44541c08c06800b001c4ca860b000a00ac019837d00cf2f44391897d1fd900ce1be8baa8057000c8cd95ed0226045c015868f01090016305800500ce55bc45e88d906fa2f440198baa80cf158c00180a723360ac4a0888c90226045c2ef822b07720bcc01588ff0936483c709837d127d00162d386210006029c30580050c7622e43fc888f0192052c08880fb037a0df45e889b1179d00162d386210006182c003919b05625044089811701f608ac07381110c7622e444c8a21000a00ac1be8d2d136234ca015c21506e50016310860b0b4e18ec45c889914421fe4001956d02ce0dcc6598365194d000e0018005000e0be411e815b2516568a002c007132a0014001860b00560a9c03382a70c1601fc09186b719cd01fe1db860b0b4e4452015c0050006182c015837d00cf1adc691402b86fa32b2002c007132a000c003800500a60a9c5db8bcd079e1ff401540058632000c1be8cad179a466c03f80fb1a4626c4690400380060fa40038639000a04e441986e500ce03ac283942080cf0f0414082f9208e0ae40cc94f906da1d2c48940058006001430585bb07d2001c14082f9079208f40ad8067019e0f541b891a3265600240c880fb0092110494c82eb20e21e7a067cccd070e3052033c00707920a0417c83f70c72141c30585bb0c4a18fc45e88d911721fe444780c9138a0ae437d86d70e5e1c6c19591951e2d0016003800305f24a2c0038003043208f4a934003800e265400183190056055400285bb0c16001c31c806706ba1adc1eb8f6303224d4c36b8d01078a0f94186899723ee17543bc83690cd250b436e8dd280cf001c18c80530b4a230c431878b17a2260c2d240338e4625ea001c5bb0c1600cc9a980910b76000c01993530c1622cc35b836b1a0100ce001800700ce) (ReplayFast.packedGroup 6 0x1c1c03b4001802200040088003070e01aa008c0110006022204bc48d008a10b204ac62f143900060008a3481230004226408980022b82043c00115d9020e0008d0e810300045f6407f800234ea03cc0011a5101de0008aae80eb0004609406b80022a82034c00115c9019e70887cd1e550196317865d0112196a02ac5c70c5a1592024c5a30f060ad201ec3e9244900e6000803c806f000401e8039006e0df40798a4900922ee45de80dd0e0e4a442e986e3176d01261e88371069e4f9c96b92910f8633bc668885b10be2174282808f0b36446c30787f911b21f746728f070ed2555ca3e943f0a6203ba01bc037000200f45248001079200f427b83c90c2e1f0c3d587a90e1a4c440c5914f0d0500de000803d0c2e0df494892d70f86166c2e785d30a06030462f8c590d82316a01ac001007200f2018c001252200f2014c7af05160a4a012c025120221943c48fe0804b1d343c188650f1e3f62010c707179d00662fd81632a9e26e2008c001146a145a004c0011a520df46754007800206ca002c0d70e0e0a6a001c0830003001c0008005004a0fa4a0e80290012000c15280110e7e49a400c837111721fe41c39447184100661b88018802300140128029000e000400182a524d20094904802900060fa4a0e8009054a188414080210e2e40c403a9399097a155c3ad8229002203eca1787f2804300940148003054a22dc7ff8021270a549a010c8b71ffe00940148003054a549c0188609004251046884031870e2a5caca8c22802322dc7ff939d2a4d001e0028001004a0a041e283e9000e07e49e88a0d005250740049209000600d4008871700ea155c114822701224ea2008c0250052000c1529269116e22e445e87f9110a2364008843d004a00a400182a50b4e0dd46148c2b01aa253403f8ddd185900465658cff1a0230744a6880324f9001e0008005004a0fa4a0e80290012482400182a5006a001c81886e10e9a5414310860b2a2a18fc45e88d90fee22e444c88b71ffe4e145658a011a02340c60e94870216462c28a902502d605cc299927d0116032c3e58867006d001e00280250052482431c800300020fa4a0e8009054a00d414083c524d222dc45c8fff20ae14343b28d85286600443058006802336145e78a8917861dbc06a80131cc21ebc078809080130f1412d823f061a46c487e89de800f4e145658cff01523402002c0050012000c29440058012001400380110062083497d8389164500c60038030800b00040048005002258441c48387170a2c4481880870e860564158403180220e245384005a412031c017862100120044b088031000a00c40089209018e00bc93488bd070e1fdc8cd80fb0266035460c40059772220c0024031802224b2004c011241200245da80012ba200449048009176a18dc0008abf00623374311860b01b2190438b8087206222f49cc87430fee0154a13804880ab08a4128895519990126818871707920a04353900d058100c60089209157e00245da863703f2000431c8115018e336c5a38ce10c12001c3108641079222dc45c8cdd0a1a03543fc88850b4e25340719317217a337c0b386fb0812097430d85130f5a1564301875f233606942e888af023e336483f814f275100260008009241200440018094801318940089209157e0024018860b25f2315c15280bd19b900c600892090c3a2afc4f38b47000e0a9414083c90e2e49a42d388b71172182c3fc8cdd00f2042c04e838d072a066c01882050192034406582c10f960db43ff84e702ee128c4ee4009a412004455f8625018e336c6708609271622dc45c905701523372000c0110002012400180550712002202ac00107120124001812f00220a9c0008157169501260008389002201240048001054e2054003404980220a9c00080490c4a00940038b23200a29c2024c011054e000401a8625079e482409840218c1255244cb835d159d00661c38a9680030044153800124120064001812f176a2d1c2de810519b9006600882a70002482400c8135176a104c55f4019804200441538001241200640048a89026e01545e840198042182c00882a700d2182c9048018804300449048123054a001c5a34019956a1adc56d401186fa290c03580190092000c29383192412004404b840680330e0c1be806b0092482400c80b50042001c37e8b26804340c43ac83c9131e1c5c31b9209070200849cc822904a224fa010d20906d601940108c9e80cb0a941479209004201546804021854a49a445e87f7006a0f244c787170c72466c07d83670266032461284ad095e019c11281bf2916049200cc06b009202d490480c7005e49a445c87f901b622f43fb88b720ae169c31b863906d60e0403b919b035e019407d850d019e02dc05c811f090a008400c8c288043209c099808126de174401040b78c42169c05b828f00a9033e52f8d2a81730eec92d407794be33fa035c37d241202e2033d0310e2e0f241f586370e564ea48458077044901260248389009248244bb938680930df402492090006019a024c37d0632482402480c7005e033caa5956f11721fe4035868f14be34b2067d2090092031c01780b524d222e43fc80db018e00bc2d386390a1a3c542e880ce81b7297c5ae40cf8c1649a445c87f90776081452f936f2af634aa063c21d006a001a024d2090092)) (q (ReplayFast.packedGroup 6 0x473c48382bf0f320092055c6530b9202aa06fc44b0cce0b4a065d08f240a1324a5b405d8006017478340c78d424362046c433000501e613082bc803b00741c5838706ea2d4200ec01d1c2d01a647588ee80c30234001402b893e00ac00140378936202400140358b7e000a003c92126e1000e001800700f21f0c01a90c119b201a42e7838316b500d6001800700f21f0c6928035006e336201ac0690006001c01a8079137a0fa41f283eb00c22f345018d270b922d6c0c980c680d3000c003929100f100de001800706d61a3403090b71a4d00d6001800700f24a44001800700f200d42e78b5b0f86430466c936d18e218bc50e8ad706ee032c03084c5060500d600180071a4601e43e1936d18e218bc692860f143a2b5c46280d3137a336492a88130fee034c001800700f2236c8c580fb11e22f32003c18d000d002606a87e0800f1f14003400380061f0c3178037006a00240348a1d19722f641688d3e80d300dc01a800900d20d3c5cd8c4f05a231f2034c03700361e9c0014037800600dc0f2837100c100de00187c300120fb49dc400980d200dc06f80d300060fa400483d1137a0df49cf8ce681bf0fa400189bd06fa2b0201bc0df07d2000c034850301c603744de8ce506f600dc04840e38006037c28183e90c5e038c308860f1a821f0c4de925119ca0dec04840e3801201a41d5956a81bf4b5c0014009800600241f489bd06fa2eda034c3e90006050c4de837d18b1002600187c31035000e01c806900060fb400440db8af2176206bc0d501a6320a05cc0b9012101d60ea8074810717e432c406181061f0c0308035178a020c685862f143a34240908ca109ee0f244eb8c6480c3018467e818d0105018604187c301060184632861726da342406b890b1789018656680db199e034c0418617078e43043d58d0d0df6183c7fa839300c1036e3e1808281af035c4eb8d0a81af020c6328d0b024215146504007800e00e403440d187d24a92000d2090001031606283ae819705b40698ea32312397a05ec2ef0895021630b803880d7034c04240638c9a15fa02bcecd1ec251a470e402b8b4254ac232845b1f75006e01c92d700c60be4015801b00ae1c6c0a485030a0a1b941c5806b122616fc0ec86531fba1a0a035c06b186501ce3298f3480c7177c96b40578c5e006c17c80571afa3c0c77e91650292050428185050bbe431c7008e831e0209e4031846512263bfc35691410aee193498f884c80c701ac0394057a5ae0be405e917122ca00ac031812d0292051c0a085030a0a177c86380570196034436c8c3281a302f428185050bbe0be48b291710292431c09680630056051c0a0805701961b64035c06b186a04845c540cb88c6245422f8d5322821b1470395990de6059202bd0c71c123994745805708c224540658f2280af431c7048057051e01cc25d8f2d055e4dcc1e18e1321c1032e8a091852b3a1704a7480d6817b0be40968f1b0292051c0a085030a0a177c7058e691d1a02f423186e51e5d02f602b828f00e612ec79b82af1da2438413482771dc24d247974073997234fc0878bd880cf11fc83940238be2471a00dc01b25ad00761c488a6803701cc015806305fa051c2818505003a008c03385c1003603444e840678a061414015806305fa1cec4e84023803a14142818653029200ac2a68022803b140c282908f028e05240158063019602e40278f932482150c21586130cd2019c32580bd05820e841e28603030e007425940cb8a0614148478147029200ac03180cb11e610a421586130d4a036c32c85f70ab6372443483c5066d036e214861311e6423c32581cd0a86443c05e90e48197013c0e6407380c607e431892d7028e0504281850511e2086c10f908f074a037c1f1817f11e600346af851b0b86493a015c063012203ac30a850300560abc15082ab225249848e884e5252601441b6860100e6032c0a6811707d626b2039c2fd05f2018c04885030c2a03ac01582af01b64744930848900c60abc04891d101d60be41b682a109ca180405d853f03c500ae03180910a0600ac01a8072819704f4837821a80e7018c048807309120382039c2fd00c601cc17c86b301b501ce03180910a060be417e80cb0cba036c03980450916201a065c2f900c6024407585030a7e038c4c080cb01c219241f289c281c71524476814c81c3140c2c540cb80c60244281861501d60be417e866b0cce459438a912924c2474420f86a90832108c06540df8736512a065c5d90f6a097c4a880cb01b72c6c57a8b0f05a22c5206cc6170d31035e75e81d31d4d03461e293432672153484793cc819737ec359848b0dc902e60ed80b903a6078475d40b99c0e075c6f7406380724a4406580b905f200e42e485d30dca185c1e4803501a218bc3e180630aa21eac06782af08f2384c61b8c391716280c60f40d183ca00e2067cfdd22821a0a065c0310b9e00e2063cd21195a348c9268bcc817b0eb414840b98072052496b40b78be6428205ac61505ae4a6a054c09b0142051409f84df0635027630b8d6c810f4b5c2818090806b00e401a87c324a6184c8cd83eb0c6207e485887bf2766196445786ed0e0100d6043803501134a4496b85050bb1021e1f592530c6207e498986170f861dfc94840778c261a0203acdef03be3a72035cc090a0a01d2008d2b9010e) (q (ReplayFast.packedGroup 6 0x6463e380aa831f140c055418d89fe02aa0c3c65d0155060e32d80aa82ff1964055417d8cae02aa095c6530155049632880aa8247193405540a98c9602aa053c6170155028630a80aa804b009404dc01b1dd9009605580252536006c77480a7003602a2012d16b01564a6c05380a10136006c01288770cae049409140258156006c468814512de41c4225831302ee009476b8e67057a04aa0bcc1791ed20454714417981fe044c7114177808e4cf209bc0ab0a06006c4b781371eda1cb47b74087810e02aa0b9c62f0155034606880aa82e34b5c055416d815600d40748f230ca63be20b0c6790155057e362802da0fa006c038802c82b33b2c13382731c35055e07f8f7482430234017407f80fe1f0c699807f0c2e4db4090890b01010486696807f079213dc0908cb2825f03fc0018fb681cf05647284001800204bc56c400182ae2b0c0008a8b01ce0fa455b82d115cd055e097837d15b10006000815707ea2b620abc3eb06fa039c561412f831a0002079c0d501a6320206ecf7702063dc204ac0dd1f66025472840f19ed21aec7b940398a0a00e2062c0f10ca603ca03ec0c500f902a60848107020237fc777916f1dcd0096225866720e60514038801b0086237c12280af004a473c2e48083015103ce7d58fd302063ef2078c0f102be05840838fa081e33ec47ea81031f81037606e810900063e9206ece41020238e204ac1051f910226341803d22c901ce0988c7280c71f0c8d0401f82ba194c08f401b82da018c078801f0072006c0798d2e8037018c078801f1a6a007c00d806301e231e40ab8bd50e8a32d41f48c2f01ce14aa031c0390f8600e430b806325a600e2031c0390b8e1b9407480730072171c07480390b8e55d2010c1950c520ef400389b30ed220349128fff0af9007e00f85630042065401c87c30c2e007c0e881572522022476085cd0392446c0978062804300e43e1862f02da055c078801b173205c450e910d00422f3c0748bd101ba184404a41718ac6022600f81d1011200e20b6c389003d02763b1809c812b4aa429e873680631f0c01e401f80721f0c01c8095003e00c20a4cd891afa000c0a940e3a47600e2060cec31bee09a4762401f8122038c06080390ba61b943268653029217242e7801b003e04f2060c0390c9a194c2e780c082d71b940ae416981d2394c7ea81091f95058e0b18e4f1c6a044c729416382c63ec407f8fb482c704540018fd4804300845cc40c5818a180a0b0c15f1f69007e22386730cce4cf400f415781e257440514063a5ae1f0c031414f829e38120a9ce0902ae381a092d2110cf6054a091c1230ca2049478b415f822604047e5415d9e123bf40818f1682b713242a9411b8236040c0898f7280f301e427141599cae044c71c4157822638020aac6e5023d0546087802e827702fc09d414f9e2e045477e413d827a380470481031c05053607d8e08828f1454369404f823e013c440414181d20234786413d827a3c040828f0c827b042c08a8efa8277133425941398c5a52da09bc0450856199c2254135801610b2098c38717f103c60c6803880b3016483e40c9a43a465c15b905480a718dc0294081810203240c68bd2819303241be8bbc819302045c7862f01921f0c1e384f70ac22eb405188d5179103260c680808187127408f406980021f0c03480c302622b649b68aa50192187c27b856115122ad4565831f15b503260988ad9000201a406180f10f86185c293862f07360f1c88487a30f7a2afc90593110e3627d451081dd0192225c88384e720ae2b6c2518627011a13ca098c00100d2030c09883c707922afc4f68aa48263000403480c304a613dc2b083eb156a2b2c544857b142503e61bb8a7480d300043e190b70c2e18bc32c80010b9201a2078c0010f86027455f80f1005e42dc1b58aca81e3000430b87c30f520f24552862f07361ef404e8abf0f4a27d41b580dd159628bc56c4053856203e489f919b01e2014a097cd6b207d04b606a8bce825743345f8411f823e3c3479181011e01049677e81131e29048e7958f0702263cd208fc11f020e044c77d411f9e16040c77f411d8c5a1974885847b2885020e2f9808282373da40838f66822f114420a400388c2000a08ac4630005044e22f80028117022c00141118b5a000a087c5ab000504362cf800282171174001410988b6000a083c4590005041622b800282071154001410188a6000a07fc465000503ee36d800280bf171402f40118df6004205ac503016903c62c48160812f1a6c04b409d813a02aa073c9bd0155033683995790031030e0c6802e81470bfc00d8304810b16dc001401f8f56007c3d2405f8a36016489881ab00bd01f637b860280eb1b3403e862d20c5011e01c80e3008e00c4329917700c71414026c0030dae3cd2023c0392522011c01c80e30a06021400d83c90ca6191c3d587a90e1a35e406186030a8e1d04871852502ba07b403a8090808f00e40718503010a006c1e4862d0062194c2e485c10f561ea4048870d1af20334061806300ea20b40c480e7008e0ae41d290f0808f006c02680a3008d03be00186e5081d02e60f780b88187134c25980c3029503a636b800281c74b5c01c40a38036039c84880a280330064250800281bf000c3728018815700e40004025808601c4924907322d602ac06f83c5015e) (ReplayFast.packedGroup 6 0x6c0168033130e19c4454807a801f003404a8002801b005401c801b001a199c34d86a1005a013c0958084801b0054025801b0296000c0c780390aea10ac006800f001635e4041807b008e1aec372803a810722a426892e30ce2020c09586e5010b02247cb4083aab24044027403b831e02e400a8003033600e400d8105038e064c0bf803b009f013c08b8168808f066c0d390dc802b012c00d814b0006063c45780150106011c6bc81730a82018a041c18f115e000c0cd842522ca278c0b981fb22c1005605f80390dca020c061400380721b9400d8099018a023c001812b017e0292001c039011e41c421880c50132063c00a84270096006c7c78e6f1ed600b40018f5b1f0e12ec362813f20e6008c0f08f91017a021c16580851975023e01c808e818b026401c818f00763cd204cc039031e0054213801b018a00ec0bb802d01b9011e0c780470131031606280390036033405f80dc819b00e400d812b017e046a062c03900360314044872d02563dbc0898f88818b00e400d8f97025603140b181371f1102967ef80899f2a1cb47cc40158cd2199c0b98015014a02243df839b014e062a03ec035010d005600a812b00f9005600a812300fb02fc0664015803600e48b280e70232063c00a8ed90112005c1f481730cd6012c07780cd0296527c1d4839f075a01f42bc852481df41c48a082eb075a161a073c0390dca4614047c0cd0256023c02e40cd811e00e40aa408f8072023a05fc04b0072057a054c0a90212055a054ce25020e38aa016c04b007200b204ac04b003600e40d28033010704ac066407b8352066c849404b807201ec0d3804b028a06a4041957901520252041c07b0152069c041406d82a601b408a80ff1dfd01ee03d80390dca048c09280838096051401c80e7025e3f6c08a8fb280f700e4078807b02561b9402581450072016679a80591c2101ee0a2804b007203bc041813b0ce219a40c780bf00721344223807b25da40fc01c81450096027a078c0e301e217fc0258145007203dc095813d2406033a07bc04b028a00e400d8002819b3c4c0668103021638e2078c60301e2012c0a280390dca0522078c603025600e43728ddf007203a202cc1151e0d012e0c7803900362304908908f00961374334819b027601640d3853b0c060e841d680f1269d01669008039031e484400d88c10cd204ec333814500b103c615d80f680b3066c02c8dad1c563e1c08480f11ee901660cd840900b238a46ac81071c4a03c683e86bb00f606a42c3913080b3066c07f810b1b5603c47b981a90b0e016208bc71b1f121cb47ba81091c5504160d181b6819b395c0828fb6815b029c3d54065834606840e58064807700ec095817080771b9401d8117015a029405880188077045c056850b007606f40664117815a05dc37280a500360cfc01d40ad814a02b2080cf871c52042c7b940adaa5202ae0cd81b480db01b40a9400382f23dac7c380031c55029609581b6813f054c03680ff022a075a036cf2300063c02027cf2f1e4a03fc70540418252109c33d84290cce4534015403b820202aa014c0230862067c0d480a103b200a428d87251c3200940e240298dca067c01480230862047a014c19f008a403c04b88c6804b06a434a858903d5008e0cf81a900460094053817c8047008c0cf8071013e0552012c19f004a01040f880a5005216348b580e90dcd00a605286e5014a067c02740258352067c01280ad08f6124c0368f0d033e008c01487911f3900a60cf81e70d2a06a401280ad0f223aac08e8f5f04de00ec6e88f4f033e1e1c3c68fc71f923f143538028807700ec344882b10da045c29887871f8a3f1c7e487990f5e3f043968fc2823b067c3c883572b5d01b60d4819f004a02b40b3819f023a11ec0364167833e06a401280ad08f6124c78640298f3200a2036c5950f5e1e447e1878d0e5a3f143cc8fc0804706a40cf8025004606cc03691bc8047025c0d4819f004a07b47868791012e06a40cf802503da01147df81671d56079caec8023090e403c0f741678352067c01281ed012e3efc0228167253a073c21781ef8f1a3f120f6c04500e211d4056410183da3ea40808fba83db02ac08381131f35037e24c80de83d702840fe9032837b029c0de41e580360c1a087c10f011a03ec7df41e382e6009209bc113026d078674a81131d2502ae7d38fb902063f3a010c0210155018e03180aa81b303640554031806202aa044c0890155031606280aa803f007c055411d823a02aa064c0c9015504e609c80aa83bf4b1c055405b80b602aa070c0e1015501d603a80aa80ab015405541dda51e02aa041c0830155033e06780aa816b02d40554023804602aa05bc0b7015501de03b80aa83b749e4055406580ca02aa01ec03d0155050e0a180aa83b321f405541d78d5a02aa0eac3a70155074e2b080aa83a313dc055408f811e02aa0e7c565015507368c680aa8397195405541c99c1a02aa0e2c9cb0155070e94180aa8383566c05541bfa6ae02aa0ded2d5015506ee8be80aa8373079405541b7a52202aa0dad0ff015506ce89280aa8363441c05541afa1ee02aa0d6d10b015506ae82e80aa835318b405541a78c8e02aa0d2c5c10155068e2e780aa83431734055419f8b9202aa0cec5c70155066e30980aa8333174c05541978f8602aa0c9c6310155)))) (q (q (ReplayFast.packedGroup 6 0x30c26b84d9001a0064264800f01f6006c53c801d004604e46e381091ba5008e007810f005d00766b28e3f0272048200dc00b001e03ec00b80150066000c01580c309ae13640068019099201846a98e4d02720444017400d83ca003200cc0c3005607040079379078a0064045814c803302cc007890301f601f475781091d59005e047800b80160634001812b002e0054016400b812a002c02780178dca0046904800b8006063400d800b014607940088017003a355c00c401d814212240da40199c26407c1b640178036002c05181e5000600540b0818d01be00dc00c901f010900461f0818d0006005416f82dd04ae09544c080e50e1e0594020841901da037c00c82a3004d002e008801b031a000c00a800b003a005c12b82551af2008c01c401d831a000c00a801d0d8e09546bc8039003a008e8f18022807300dc90a8046804709cc765401787c2545c0ac817b05da1a7435e8962801706340018f57000600540b080330046450c85480170016084c0c494d68047000c0c681848023063401980030036084c71380a30022079200ed517242e056200dc0330039000e0cb80330006026a00cc6011aaa5502001c003031a02c200ac039031a00642388014803300e400c80230036063401f803d08fe015a01fc05520c100f60c680b70355008e35f847322a606c200cd2090046006400d8039031a00fc0218039031a008c00d8019241200fc01e8056807f11fc0f281cf00ea4332011c0390d7e008c36f403d80ea073a011c47d08e6063434b8044803300e401e80190d7e1c3c23e818d0089006601e80eb003600e40c68431003201c423f803f0046418486682b3008b17bc0e74019807a006c01c818d0032010e0ce906100ad00f601c8471010d006e01c801b031a028435f84730d3a05942568645056e249200dc039031a016401e801b008a03ac02188b508ea02d2022c0b70191010e01e80330036016401c818d01d601e438786cd2a2e02dc022403d80720634218805f00e211d402183510046418c333824300a200f202fc0590072063400c95a70832106ca8b91bb26c6073202cc059007211fc238819d20c2545c00d8051060d016601c818d0129014615782ad036101160c680c900e211d4af18350807300e4050805103bd00e601c80590dca41c4022801b2a2d0166038804300b10116838804500263f74ace835f0039011602286e50072547c03640398dca41c401c80130ff641c400d90cc80a33f740e44039808a1b9401c8431001e014401180b080a301143728039003206a4050809f02fd00e6838907324ce48dc904804b001e00e4017404b8026012a01cc07b1c2a00e42b4811301fe38da022d157008a41c403380510d8a017c0378e130d5248148dd841e80df45040d4804520e201bc6ab80ca80a301bc03386a900a2090c4c081650d92482406880a280df41c40228e1280cf0114838951680bf1a84161404580e211d40228059806602ba023cecb04e609d471540118502354c05d4005800600140238011045a204c46c927d1539011e002800301ea035c0c88e6c800b00146968c7713ae34ca002c3b7008e035c02f84db03fe016467783250009016626d83c706e2074c6894005808e035c02c83bb000a297c1be8d2c800b204c41d805f1a5a001463b405f8ff2216c40987f72a620fbc099808107964662023c0030002011c555405999be33bc1a78c5e808f0d3c56e403d8026006424b843100461dc473f4033836e004e0238013033200f4095805f00b20664019405f807a04ac0098199005b00b4708403d8332013a009c1e90025009602f81810352009201cce15018215a472a8f6504d23d4a016cf3502163c4a009c02d033e0664095907302d6067c0cc803b005a04ac0d1912f018e3ae48398097241200bc78c803900261ebc3558f1a807315b4497402d815200ec016803908f6066490480a5005d00e6016803b015200e4050803d00ce068c0d380ab21b24f3c8de806f06b2020a055c0a90dca41cc02e40a59e563c4c2b38ec080cf00e40508088807b00f40524039807200b605481870346066404d802d00ce1b94055406780ce061a055c18703320572052c0a7015205cc0bf81ad03064d2c0d180a50f7242741b093cf21b202aa052c1a312de0292055c19900b902a60cf802303b610c444a40a580ba459486c409b814202660b98182812b02840dd408f8142077a02fc19f035222fc2108025804a017a044c17302fd021e0b981ce810b0364467903080f7385403d80ff0181020e00b800b085a10a433584c928f501f66f48deb020e379203dcdf51be2044c6fb404b80961762027c0e91e2d012e02581a50076013c0d181a1016204f40a7812b019d013e0d080e9009e0684372806582563c5a027c0650342069c02784d50dca03a46c6404f80760684285404b83421b92023c1990dc9010620c81b08077000c0b840398006142a019c19f034606fc83f8667026900b6245867a801f003c07080030156010200ac0a10369003e372809b000600640f1807c801b02a408040038006012c0c7803900360034007843122d600b4019896f004605dc0d2807d1f11003e0078039031e0034001916f020a021c00d816c801f00e400780e3003d003e01c86e500720172006c0390dca012c00d814b002a003400780c2802b000c025818f0072) (ReplayFast.packedGroup 4 0x9200ac02524960022000c015000100de0968000806303cc000400980120002017c17300ed00b607e8000805700ec0174029a3160002013d39f0001009626d80008047034c000401f81aa0002001c03b01e90006904803b003e2b6c01d801f00d22b7404e8abf000600044eb836b154a06e4565401f800600cc00dc3890121003e1f58142800706dc0078002803303a437280651e69003e0ea803102e2063400786e51fba006a001c03b0006016c1f68303032e3be2001c1730076006400f8a990006085c3ba8030803f55c405081df037606340254019803205cc193401980762b2c07c81730076028400f8a8907d60064af69007031a024c52286e502822b6a00fc03b1596007c0c68023004a01a456e402582e6063407480290026009437281f11b1a056c036402380762b6c049808d004e008c56e4027821a051a011c03b013a0dac55f401f8026070a00ec18d02e1006e00f805c8033004c0d74017807601ac4b08000802b00ec0cb81dd079203d40358e6c802300ec09340078c5206540b7860f00920e340058783000d003e2648123034e004c26a80db0c050036372804c80171a140ba400380221b9407d801b0116005401980030016005c01580c309ae136400680190992003c6b28e4d0272054200dc0150066000c00580170056)) (q (ReplayFast.packedGroup 3 0x6601a86e5002100169048197014e00341c480051e420224017818d033a34b400c802100550066053800d071200140398089005e067400d400d832e00cc0068090800b001400f8029004e1fd41c68024802303a479a80e91e4604ac0274007833a06da002d20900660064008802d007206340188091000e00ac0ce8e630b7200140cb802e800f006401c818d01220044018802d0b5e001c73181a1000900e600881e51dd500b600880150005006600c81b6803701fc003802a80230054019801b04120f24904819703a200440168e90802b065c006c0a1001a063404c4009802a00241db888b00fe205c20140258ff2) (q (ReplayFast.packedGroup 2 0xc0178081001a1bec00083b7077a2f445e7803700122e62000c005032e00640178081000e00ac005874d07120002006c19700c602b43a683b10015000e0038019003a065c01585af001e000c0068011034239f2008c19703aa029c0294007800e00d400880070dc9003600f80230262005a002c00d000a) (ReplayFast.packedGroup 0 0xdb8013002a024490480050032001c0158197003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31526 : (runProg 6 (evenMask 217) (s31526,get4 s31526 0) p31526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h40 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4469,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2326 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z141,Z3660,Z141,Z141⟩,⟨(R u93 Z1070 93),(R Z4768 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z5473 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2519 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z310,Z3991,Z310,Z310⟩,⟨(R (R Z1250 u84 84) u120 120),Z4927,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2069,(R Z5655 u103 103),Z2069,Z2069⟩,⟨Z2744,(R (R Z7447 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z500,Z4218,Z500,Z500⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z5193 u84 84),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z2223,(R (R Z6314 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3054 60),(R (R Z7664 u24 24) u40 40),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z776,Z4518,Z776,Z776⟩,⟨Z1756,(R Z5354 u84 84),Z1756,Z1756⟩,⟨(R u45 Z2383 45),Z6812,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z178,Z3718,Z178,Z178⟩,⟨Z1122,(R Z4794 u84 84),Z1122,Z1122⟩,⟨Z1870,Z5522,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z7187 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,Z4024,Z347,Z347⟩,⟨Z1316,Z4952,Z1316,Z1316⟩,⟨(R u109 Z2121 109),Z5708,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2794 56),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z530,(R Z4270 u84 84),Z530,Z530⟩,⟨(R u93 Z1487 93),Z5215,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2245 60),Z6378,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u126 Z3199 126),Z7736,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u84 84),Z4555,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1799,(R (R Z5392 u84 84) u103 103),Z1799,Z1799⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6855 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z4828,Z1146,Z1146⟩,⟨(R Z1947 u40 40),(R Z5559 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2605 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z389,Z4076,Z389,Z389⟩,⟨Z1360,Z4973,Z1360,Z1360⟩,⟨Z2170,Z5754,Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4328,Z556,Z556⟩,⟨(R u93 Z1528 93),Z5242,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2269,(R Z6567 u64 64),Z2269,Z2269⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7777,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u84 84),(R Z4631 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1833,Z5438,Z1833,Z1833⟩,⟨(R u49 Z2497 49),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z276,Z3841,Z276,Z276⟩,⟨Z1184,Z4854,Z1184,Z1184⟩,⟨Z1972,Z5602,Z1972,Z1972⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7419 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4190 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1411 u92 92),Z5005,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2188,(R Z5999 u40 40),Z2188,Z2188⟩,⟨(R u126 Z2990 126),(R Z7606 u40 40),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z580,Z4403,Z580,Z580⟩,⟨(R u93 Z1590 93),Z5279,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,Z7840,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,Z4475,Z724,Z724⟩,⟨Z1712,(R Z5330 u84 84),Z1712,Z1712⟩,⟨(R u45 Z2331 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z158,Z3677,Z158,Z158⟩,⟨(R u93 Z1083 93),Z4773,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R Z5481 u103 103),Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z317,Z4001,Z317,Z317⟩,⟨Z1254,Z4931,Z1254,Z1254⟩,⟨(R Z2078 u103 103),Z5663,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2759 u62 62),(R (R (R Z7453 u16 16) u40 40) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z507 u78 78),Z4227,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5197 u84 84),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨Z2231,(R (R Z6322 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z7668 u24 24),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4522 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,(R Z5364 u84 84),Z1760,Z1760⟩,⟨(R u45 Z2395 45),(R Z6822 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3733,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1128,(R Z4805 u103 103),Z1128,Z1128⟩,⟨(R u45 Z1880 45),Z5526,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2558 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4031,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1327,Z4956,Z1327,Z1327⟩,⟨Z2144,Z5712,Z2144,Z2144⟩,⟨(R u127 Z2831 127),(R (R Z7472 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z541,(R Z4294 u84 84),Z541,Z541⟩,⟨(R u93 Z1493 93),Z5223,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2249,Z6427,Z2249,Z2249⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7742 u40 40),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4564,Z936,Z936⟩,⟨(R Z1813 u103 103),Z5418,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2467,(R Z6861 u40 40),Z2467,Z2467⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨Z1165,Z4832,Z1165,Z1165⟩,⟨Z1951,Z5567,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z398,Z4083,Z398,Z398⟩,⟨(R u28 Z1370 28),Z4982,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2175,(R Z5791 u103 103),Z2175,Z2175⟩,⟨(R u113 Z2939 113),Z7495,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z561,Z4336,Z561,Z561⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5251,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2275,Z6579,Z2275,Z2275⟩,⟨(R u126 Z3306 126),(R Z7781 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z4734,Z992,Z992⟩,⟨(R Z1840 u40 40),(R Z5446 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2507 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,Z3860,Z286,Z286⟩,⟨Z1193,Z4869,Z1193,Z1193⟩,⟨Z1976,Z5611,Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z465 14),Z4196,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u28 Z1416 28),Z5014,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2199,(R Z6055 u24 24),Z2199,Z2199⟩,⟨Z2999,(R Z7645 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z600,Z4426,Z600,Z600⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5287 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2303 45),Z6757,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4487,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1734,(R Z5334 u84 84),Z1734,Z1734⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z163,Z3684,Z163,Z163⟩,⟨Z1101,Z4778,Z1101,Z1101⟩,⟨Z1862,Z5509,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z323,Z4006,Z323,Z323⟩,⟨(R u93 Z1287 93),(R Z4939 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u120 120),(R Z5672 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z2777 126),(R (R Z7459 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z512,Z4235,Z512,Z512⟩,⟨(R u29 Z1472 29),(R Z5202 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2237,(R (R Z6330 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z7674 u24 24),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z4528,Z894,Z894⟩,⟨Z1765,(R Z5368 u84 84),Z1765,Z1765⟩,⟨(R u109 Z2412 109),Z6841,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1135,Z4813,Z1135,Z1135⟩,⟨(R u109 Z1917 109),(R Z5534 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),(R Z7277 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4058 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1350,Z4961,Z1350,Z1350⟩,⟨Z2156,Z5720,Z2156,Z2156⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z545,Z4319,Z545,Z545⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨Z2253,Z6535,Z2253,Z2253⟩,⟨(R u127 Z3243 127),Z7749,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R Z4592 u103 103),Z960,Z960⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨Z2475,(R Z6868 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u14 Z258 14),Z3823,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1172 u24 24),(R Z4841 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1957,Z5589,Z1957,Z1957⟩,⟨Z2628,(R (R Z7407 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z404 u80 80),(R Z4090 u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1401,Z4991,Z1401,Z1401⟩,⟨Z2179,Z5838,Z2179,Z2179⟩,⟨(R u60 Z2950 60),Z7546,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z565,Z4370,Z565,Z565⟩,⟨(R u29 Z1556 29),(R Z5260 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2283,(R Z6606 u40 40),Z2283,Z2283⟩,⟨Z3320,(R (R Z7802 u40 40) u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z4738,Z999,Z999⟩,⟨Z1846,Z5454,Z1846,Z1846⟩,⟨(R u113 Z2511 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3875,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1198,Z4883,Z1198,Z1198⟩,⟨Z1996,Z5619,Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4207,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5023,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨Z2211,(R (R Z6235 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z3025 u63 63),(R (R Z7651 u24 24) u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4432,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1641,(R Z5313 u84 84),Z1641,Z1641⟩,⟨(R u109 Z2314 109),Z6769,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4495,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1750,(R Z5343 u84 84),Z1750,Z1750⟩,⟨(R u109 Z2360 109),(R Z6805 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z167,Z3708,Z167,Z167⟩,⟨(R Z1117 u24 24),(R Z4788 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1866,Z5514,Z1866,Z1866⟩,⟨(R u113 Z2550 113),(R Z7145 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,Z4015,Z332,Z332⟩,⟨Z1307,(R Z4943 u84 84),Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R Z5681 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2783 u120 120),(R (R (R Z7463 u16 16) u40 40) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z524,(R Z4262 u84 84),Z524,Z524⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5211,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2241,(R (R Z6343 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u126 Z3195 126),(R (R Z7684 u24 24) u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z4533,Z926,Z926⟩,⟨Z1787,(R Z5376 u84 84),Z1787,Z1787⟩,⟨Z2435,(R Z6847 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R Z218 u13 13),Z3759,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1142,(R Z4818 u103 103),Z1142,Z1142⟩,⟨Z1931,Z5542,Z1931,Z1931⟩,⟨(R u49 Z2591 49),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z382,Z4071,Z382,Z382⟩,⟨(R Z1356 u92 92),Z4969,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2162,Z5732,Z2162,Z2162⟩,⟨Z2893,(R (R Z7481 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z550,Z4324,Z550,Z550⟩,⟨(R u29 Z1505 29),Z5238,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2258 60),Z6546,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7769 u40 40),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z981,(R Z4625 u103 103),Z981,Z981⟩,⟨Z1826,Z5433,Z1826,Z1826⟩,⟨(R Z2484 u80 80),(R (R Z6902 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u14 Z264 14),Z3829,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1178,Z4850,Z1178,Z1178⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7414 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),Z4997,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2184,(R Z5982 u24 24),Z2184,Z2184⟩,⟨(R u126 Z2978 126),(R Z7571 u24 24),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u28 Z573 28),Z4379,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1580 93),Z5268,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2292 u124 124),(R Z6651 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3327,Z7821,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1009 28),(R Z4743 u103 103),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1850,Z5458,Z1850,Z1850⟩,⟨(R u113 Z2515 113),(R (R Z7015 u40 40) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3983,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1230,Z4923,Z1230,Z1230⟩,⟨(R Z2001 u40 40),(R Z5627 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2731 u125 125),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z488,Z4211,Z488,Z488⟩,⟨(R u28 Z1424 28),(R Z5031 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2218,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2218,Z2218⟩,⟨(R u127 Z3043 127),(R (R Z7660 u24 24) u40 40),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4443,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5318 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2319 109),(R Z6778 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4470,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5327 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6784 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z146,Z3671,Z146,Z146⟩,⟨(R u93 Z1076 93),Z4769,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,Z5474,Z1855,Z1855⟩,⟨(R u113 Z2520 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z314,Z3994,Z314,Z314⟩,⟨(R Z1251 u120 120),Z4928,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2071,Z5656,Z2071,Z2071⟩,⟨(R u56 Z2746 56),(R (R Z7449 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z501,Z4219,Z501,Z501⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5194 u84 84),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨Z2224,(R (R Z6315 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R Z7665 u24 24) u40 40),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4519,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1757,(R (R Z5355 u84 84) u103 103),Z1757,Z1757⟩,⟨(R u45 Z2384 45),(R Z6819 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,⟨Z1124,Z4801,Z1124,Z1124⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨(R u113 Z2555 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4027,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u28 Z1318 28),Z4953,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u109 Z2122 109),(R Z5709 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2797 56),(R (R Z7468 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z531,(R Z4271 u84 84),Z531,Z531⟩,⟨(R u93 Z1489 93),Z5216,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2246,Z6379,Z2246,Z2246⟩,⟨(R u126 Z3202 126),Z7738,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u84 84),(R Z4558 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1800,(R Z5397 u84 84),Z1800,Z1800⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6856 u40 40),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z4829,Z1147,Z1147⟩,⟨(R Z1948 u40 40),(R Z5560 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2612 113),Z7314,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z391,Z4078,Z391,Z391⟩,⟨(R u28 Z1362 28),Z4974,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2171,(R Z5762 u103 103),Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4330,Z557,Z557⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5247,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2270,(R Z6571 u40 40),Z2270,Z2270⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7778,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z986 u84 84),Z4651,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,Z5443,Z1834,Z1834⟩,⟨(R u49 Z2502 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z277,Z3847,Z277,Z277⟩,⟨Z1186,Z4861,Z1186,Z1186⟩,⟨Z1973,Z5603,Z1973,Z1973⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7421 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4192 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z5006,Z1412,Z1412⟩,⟨Z2189,Z6003,Z2189,Z2189⟩,⟨(R u126 Z2991 126),Z7612,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u28 Z581 28),Z4421,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u93 Z1591 93),Z5280,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2299 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z741,Z4479,Z741,Z741⟩,⟨Z1723,(R Z5331 u84 84),Z1723,Z1723⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6789 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z160,Z3679,Z160,Z160⟩,⟨(R u93 Z1088 93),Z4775,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,(R Z5482 u103 103),Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z318,Z4002,Z318,Z318⟩,⟨(R u29 Z1267 29),Z4932,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5664 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u126 Z2768 126),(R (R Z7454 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z508 u78 78),Z4231,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5198 u84 84),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨Z2232,(R (R Z6323 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u60 Z3066 60),(R Z7669 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4523 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,(R (R Z5365 u84 84) u103 103),Z1761,Z1761⟩,⟨(R u45 Z2397 45),(R Z6823 u24 24),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z189,Z3735,Z189,Z189⟩,⟨Z1132,Z4806,Z1132,Z1132⟩,⟨(R u45 Z1885 45),Z5527,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2574,Z7258,Z2574,Z2574⟩⟩,⟨⟨(R Z352 u103 103),Z4054,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,Z4957,Z1341,Z1341⟩,⟨Z2145,(R Z5717 u103 103),Z2145,Z2145⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z542,(R Z4295 u84 84),Z542,Z542⟩,⟨(R u93 Z1494 93),Z5224,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2250 60),(R Z6466 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7743 u40 40),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z4567,Z941,Z941⟩,⟨(R Z1814 u103 103),Z5419,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2469,(R (R Z6862 u40 40) u64 64),Z2469,Z2469⟩⟩,⟨⟨(R u14 Z249 14),Z3801,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1167,Z4838,Z1167,Z1167⟩,⟨Z1953,Z5572,Z1953,Z1953⟩,⟨(R u113 Z2616 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4084,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1375,(R Z4983 u103 103),Z1375,Z1375⟩,⟨Z2176,(R Z5817 u103 103),Z2176,Z2176⟩,⟨(R Z2942 u125 125),(R Z7505 u24 24),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z562,(R Z4338 u103 103),Z562,Z562⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨Z2277,Z6591,Z2277,Z2277⟩,⟨Z3317,Z7782,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R Z4735 u84 84),Z993,Z993⟩,⟨(R Z1843 u40 40),Z5447,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2508 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1195,Z4870,Z1195,Z1195⟩,⟨Z1989,Z5612,Z1989,Z1989⟩,⟨Z2705,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),Z2705,Z2705⟩⟩,⟨⟨(R u14 Z466 14),Z4198,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5015,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨Z2204,(R (R Z6110 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u60 Z3002 60),(R Z7646 u24 24),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z606,Z4427,Z606,Z606⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5292,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2306 45),Z6758,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z750 u13 13),Z4491,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1735,(R Z5335 u84 84),Z1735,Z1735⟩,⟨(R u109 Z2356 109),Z6793,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z164,Z3686,Z164,Z164⟩,⟨Z1102,(R Z4784 u84 84),Z1102,Z1102⟩,⟨Z1863,Z5510,Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z7108 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z328,Z4007,Z328,Z328⟩,⟨(R u93 Z1292 93),(R Z4940 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5673,Z2083,Z2083⟩,⟨(R u126 Z2778 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z518,(R Z4254 u84 84),Z518,Z518⟩,⟨(R u29 Z1474 29),(R Z5203 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,(R (R Z6335 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7676 u24 24),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z4529,Z906,Z906⟩,⟨Z1770,(R Z5373 u84 84),Z1770,Z1770⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6842,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z193 u84 84),Z3741,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1137,Z4814,Z1137,Z1137⟩,⟨(R Z1920 u103 103),Z5535,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4064,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1353,Z4966,Z1353,Z1353⟩,⟨Z2157,(R Z5725 u103 103),Z2157,Z2157⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z546,Z4320,Z546,Z546⟩,⟨(R u29 Z1501 29),Z5235,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2254 60),(R Z6538 u40 40),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u127 Z3245 127),(R Z7753 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z87,Z87⟩,⟨Z962,Z4596,Z962,Z962⟩,⟨Z1820,Z5426,Z1820,Z1820⟩,⟨Z2478,Z6869,Z2478,Z2478⟩⟩,⟨⟨(R u14 Z261 14),Z3826,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1173 u24 24),Z4842,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1960,(R Z5590 u103 103),Z1960,Z1960⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7409 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4091 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1402,Z4993,Z1402,Z1402⟩,⟨Z2180,(R (R Z5970 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u60 Z2961 60),Z7555,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z567,Z4373,Z567,Z567⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2286,Z6630,Z2286,Z2286⟩,⟨Z3321,(R Z7803 u40 40),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1003 28),Z4739,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1847,Z5455,Z1847,Z1847⟩,⟨(R u113 Z2512 113),Z6994,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨Z1199,Z4889,Z1199,Z1199⟩,⟨(R Z1998 u40 40),Z5620,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2719 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4208,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u28 Z1421 28),Z5024,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2212,(R (R Z6294 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u127 Z3037 127),(R Z7653 u24 24),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4436,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5314 u84 84),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u109 Z2315 109),(R Z6771 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4515,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1751,(R Z5347 u84 84),Z1751,Z1751⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6806 u24 24),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z172,Z3710,Z172,Z172⟩,⟨(R Z1118 u24 24),(R Z4789 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1867,Z5515,Z1867,Z1867⟩,⟨(R u113 Z2551 113),(R (R Z7151 u40 40) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,⟨(R u28 Z1309 28),(R (R Z4944 u84 84) u103 103),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2110 109),(R Z5682 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R (R (R Z7464 u16 16) u40 40) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z525,(R Z4263 u84 84),Z525,Z525⟩,⟨(R u93 Z1484 93),Z5212,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨(R u126 Z3196 126),(R Z7733 u40 40),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z4534,Z927,Z927⟩,⟨Z1788,(R Z5377 u84 84),Z1788,Z1788⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6848 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,Z4820,Z1143,Z1143⟩,⟨Z1943,Z5552,Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z383,Z4072,Z383,Z383⟩,⟨(R Z1357 u92 92),Z4970,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2164,Z5733,Z2164,Z2164⟩,⟨(R u49 Z2895 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4325,Z551,Z551⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5239 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u60 Z2259 60),Z6547,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7770 u40 40),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,(R Z4627 u103 103),Z982,Z982⟩,⟨Z1827,Z5434,Z1827,Z1827⟩,⟨(R Z2485 u80 80),(R (R Z6932 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u14 Z265 14),Z3830,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1179,(R Z4851 u103 103),Z1179,Z1179⟩,⟨Z1967,Z5599,Z1967,Z1967⟩,⟨(R u60 Z2648 60),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),Z5002,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2185,Z5990,Z2185,Z2185⟩,⟨(R u126 Z2979 126),(R Z7572 u24 24),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z574,Z4380,Z574,Z574⟩,⟨(R u93 Z1581 93),Z5272,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2293 u124 124),Z6658,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3328,(R Z7822 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3652,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,Z4744,Z1042,Z1042⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨(R u113 Z2516 113),Z7019,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,(R Z3986 u84 84),Z300,Z300⟩,⟨Z1235,Z4924,Z1235,Z1235⟩,⟨(R Z2002 u40 40),Z5638,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2734,(R (R Z7444 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z489,Z4212,Z489,Z489⟩,⟨(R u28 Z1425 28),Z5036,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨Z2219,(R (R (R Z6303 u16 16) u24 24) u80 80),Z2219,Z2219⟩,⟨(R u127 Z3044 127),(R (R Z7661 u24 24) u40 40),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4447,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5319 u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2321 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4471,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5328 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2329,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z147,Z3672,Z147,Z147⟩,⟨(R u93 Z1077 93),Z4771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z5475,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z315,Z3998,Z315,Z315⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4929 u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2074,Z5657,Z2074,Z2074⟩,⟨(R u56 Z2747 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z505,Z4220,Z505,Z505⟩,⟨(R u28 Z1430 28),(R Z5195 u84 84),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨Z2225,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2225,Z2225⟩,⟨(R u60 Z3060 60),(R (R (R Z7666 u24 24) u40 40) u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4520,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1758,(R Z5358 u84 84),Z1758,Z1758⟩,⟨(R u45 Z2386 45),(R Z6820 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z182,Z3721,Z182,Z182⟩,⟨Z1125,Z4802,Z1125,Z1125⟩,⟨(R u45 Z1873 45),(R Z5524 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2556 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4028,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u28 Z1321 28),Z4954,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2133,Z5710,Z2133,Z2133⟩,⟨(R Z2813 u63 63),(R (R Z7470 u16 16) u80 80),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z536,(R Z4272 u84 84),Z536,Z536⟩,⟨(R u93 Z1490 93),Z5217,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2247,Z6423,Z2247,Z2247⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7740 u64 64),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u84 84),(R Z4560 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1811,(R Z5398 u84 84),Z1811,Z1811⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6857 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,(R Z4830 u103 103),Z1148,Z1148⟩,⟨Z1949,(R Z5561 u103 103),Z1949,Z1949⟩,⟨(R u113 Z2613 113),Z7326,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z392,Z4079,Z392,Z392⟩,⟨(R u28 Z1365 28),Z4979,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2173,(R Z5789 u103 103),Z2173,Z2173⟩,⟨(R u113 Z2933 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,Z4331,Z559,Z559⟩,⟨(R u93 Z1531 93),Z5248,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2272,Z6575,Z2272,Z2272⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7779,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,Z4655,Z988,Z988⟩,⟨Z1838,Z5444,Z1838,Z1838⟩,⟨(R u49 Z2505 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z283,Z3854,Z283,Z283⟩,⟨Z1187,Z4863,Z1187,Z1187⟩,⟨Z1974,Z5608,Z1974,Z1974⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨(R u28 Z1414 28),Z5007,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2197,Z6006,Z2197,Z2197⟩,⟨Z2992,Z7621,Z2992,Z2992⟩⟩,⟨⟨(R u28 Z585 28),Z4422,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5285 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2300 45),Z6755,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4482 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1729,(R (R Z5332 u84 84) u103 103),Z1729,Z1729⟩,⟨(R u45 Z2334 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z161,Z3680,Z161,Z161⟩,⟨Z1091,(R Z4776 u103 103),Z1091,Z1091⟩,⟨Z1860,(R Z5483 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2528 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z319,Z4004,Z319,Z319⟩,⟨(R u93 Z1281 93),(R Z4937 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5665,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u126 Z2769 126),(R (R Z7455 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z509,Z4232,Z509,Z509⟩,⟨(R u29 Z1468 29),(R Z5199 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,(R (R Z6326 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7672 u24 24) u64 64),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4524 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,(R Z5366 u84 84),Z1762,Z1762⟩,⟨(R u109 Z2409 109),Z6839,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1133,Z4807,Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z5532,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),Z7259,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z353,Z4055,Z353,Z353⟩,⟨Z1342,(R Z4958 u103 103),Z1342,Z1342⟩,⟨Z2150,Z5718,Z2150,Z2150⟩,⟨(R u56 Z2841 56),(R (R Z7474 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z543,(R Z4296 u84 84),Z543,Z543⟩,⟨(R u93 Z1496 93),Z5228,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2251,(R Z6470 u24 24),Z2251,Z2251⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7747 u40 40) u64 64),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,Z4568,Z957,Z957⟩,⟨Z1815,Z5420,Z1815,Z1815⟩,⟨Z2472,Z6863,Z2472,Z2472⟩⟩,⟨⟨(R u14 Z255 14),Z3811,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1170 u24 24),Z4839,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1954,Z5587,Z1954,Z1954⟩,⟨(R u113 Z2617 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4087,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1380,Z4985,Z1380,Z1380⟩,⟨Z2177,(R Z5818 u103 103),Z2177,Z2177⟩,⟨Z2946,(R (R Z7511 u24 24) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z563,Z4344,Z563,Z563⟩,⟨(R u29 Z1554 29),Z5258,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2279,(R Z6599 u64 64),Z2279,Z2279⟩,⟨Z3318,(R Z7786 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z997 28),Z4736,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1844 u40 40),Z5448,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2509 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1196,Z4871,Z1196,Z1196⟩,⟨Z1990,(R Z5617 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z471 14),Z4203,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u28 Z1418 28),(R Z5021 u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2209,(R (R Z6174 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3003 60),(R Z7647 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4428,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6763 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,Z4492,Z767,Z767⟩,⟨Z1736,(R Z5340 u84 84),Z1736,Z1736⟩,⟨(R u109 Z2357 109),Z6799,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z165,Z3688,Z165,Z165⟩,⟨Z1114,(R Z4786 u84 84),Z1114,Z1114⟩,⟨Z1864,Z5512,Z1864,Z1864⟩,⟨(R u49 Z2532 49),(R Z7112 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z329,Z4008,Z329,Z329⟩,⟨(R u93 Z1293 93),(R Z4941 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5674,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,(R (R (R Z7461 u16 16) u40 40) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z519,(R Z4258 u84 84),Z519,Z519⟩,⟨(R u29 Z1476 29),Z5209,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,(R (R Z6339 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7677 u24 24) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z907,Z4531,Z907,Z907⟩,⟨Z1773,(R (R Z5374 u84 84) u103 103),Z1773,Z1773⟩,⟨(R u109 Z2421 109),Z6843,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1139,Z4815,Z1139,Z1139⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4066,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1354 u92 92),Z4967,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2158,(R Z5726 u103 103),Z2158,Z2158⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z547,Z4322,Z547,Z547⟩,⟨(R u29 Z1502 29),Z5236,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2255,Z6542,Z2255,Z2255⟩,⟨(R u127 Z3246 127),Z7754,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨Z979,Z4603,Z979,Z979⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨Z2482,Z6872,Z2482,Z2482⟩⟩,⟨⟨(R u14 Z262 14),Z3827,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1175,Z4843,Z1175,Z1175⟩,⟨Z1961,Z5591,Z1961,Z1961⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R Z4994 u103 103),Z1404,Z1404⟩,⟨Z2182,Z5974,Z2182,Z2182⟩,⟨(R u60 Z2962 60),(R Z7556 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u28 Z568 28),Z4377,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2289 u124 124),Z6635,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3323,Z7818,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1004 28),Z4740,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1848,(R Z5456 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2513 113),(R Z7000 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3976,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1200,(R Z4921 u84 84),Z1200,Z1200⟩,⟨(R Z1999 u40 40),(R Z5625 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2720 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4209,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5029 u103 103),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨Z2214,(R (R Z6298 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u127 Z3038 127),(R Z7654 u24 24),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4438 u103 103),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5315 u84 84),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u109 Z2317 109),Z6772,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),Z4516,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1753,(R Z5352 u84 84),Z1753,Z1753⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6810 u40 40),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z174,Z3715,Z174,Z174⟩,⟨(R Z1119 u24 24),(R Z4792 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1868,Z5516,Z1868,Z1868⟩,⟨(R u113 Z2552 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,(R Z4019 u103 103),Z340,Z340⟩,⟨(R u28 Z1310 28),(R Z4946 u84 84),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 Z2115 109),Z5688,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2791 56),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z528,(R Z4267 u84 84),Z528,Z528⟩,⟨(R u93 Z1485 93),Z5213,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2243,Z2243⟩,⟨(R u126 Z3197 126),Z7734,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,Z4535,Z928,Z928⟩,⟨Z1789,(R Z5385 u84 84),Z1789,Z1789⟩,⟨(R (R Z2457 u16 16) u40 40),Z6849,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z4826,Z1144,Z1144⟩,⟨(R Z1945 u40 40),Z5553,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2603 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,Z4074,Z385,Z385⟩,⟨Z1358,(R Z4971 u103 103),Z1358,Z1358⟩,⟨Z2165,Z5738,Z2165,Z2165⟩,⟨Z2916,(R (R Z7484 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z554,Z4326,Z554,Z554⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5240,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u60 Z2261 60),Z6559,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7771 u40 40),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u84 84),(R Z4628 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1828,(R Z5435 u103 103),Z1828,Z1828⟩,⟨(R Z2486 u80 80),(R (R Z6933 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u14 Z267 14),Z3831,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1180,Z4852,Z1180,Z1180⟩,⟨Z1969,(R Z5600 u103 103),Z1969,Z1969⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4102,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1409 u92 92),Z5003,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2186,Z5994,Z2186,Z2186⟩,⟨Z2982,(R (R Z7577 u24 24) u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u28 Z575 28),Z4399,(R u28 Z575 28),(R u28 Z575 28)⟩,⟨(R u93 Z1582 93),(R Z5277 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2294 u124 124),Z6659,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3333,Z7830,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4745,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R Z5465 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2517 113),(R Z7021 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z3989,Z308,Z308⟩,⟨Z1241,Z4925,Z1241,Z1241⟩,⟨Z2003,Z5653,Z2003,Z2003⟩,⟨(R u56 Z2737 56),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z495,Z4215,Z495,Z495⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5037,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨Z2220,(R (R Z6310 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3045,(R (R Z7662 u24 24) u40 40),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5320 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2322 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z4472,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5329 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2330 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z148,Z3675,Z148,Z148⟩,⟨(R u93 Z1082 93),Z4772,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨(R u49 Z2523 49),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z316,Z4000,Z316,Z316⟩,⟨(R (R Z1253 u84 84) u120 120),Z4930,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5658,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2750 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4222 u103 103),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5196 u84 84),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨Z2229,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2229,Z2229⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z7667 u24 24),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4521 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,(R Z5363 u84 84),Z1759,Z1759⟩,⟨(R u45 Z2393 45),(R (R Z6821 u24 24) u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z185,Z3724,Z185,Z185⟩,⟨Z1127,Z4804,Z1127,Z1127⟩,⟨(R u45 Z1879 45),Z5525,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2557 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4030,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u28 Z1322 28),Z4955,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2136,Z5711,Z2136,Z2136⟩,⟨(R u127 Z2828 127),(R (R Z7471 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z539,(R (R Z4284 u84 84) u103 103),Z539,Z539⟩,⟨(R u93 Z1491 93),Z5222,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2248 60),Z6426,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7741 u40 40),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z4563,Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z5403 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2466,(R Z6859 u40 40),Z2466,Z2466⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1160,Z4831,Z1160,Z1160⟩,⟨(R Z1950 u40 40),Z5566,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2614 113),Z7381,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z395,Z4080,Z395,Z395⟩,⟨(R u28 Z1368 28),Z4980,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2174,(R Z5790 u103 103),Z2174,Z2174⟩,⟨(R u113 Z2934 113),Z7494,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z560,Z4335,Z560,Z560⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5249,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2273,Z6578,Z2273,Z2273⟩,⟨(R u127 Z3300 127),Z7780,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 Z991 28),Z4675,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1839 u40 40),Z5445,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2506 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3856,Z285,Z285⟩,⟨Z1190,(R Z4868 u103 103),Z1190,Z1190⟩,⟨Z1975,(R Z5609 u103 103),Z1975,Z1975⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4195,Z459,Z459⟩,⟨(R u28 Z1415 28),(R Z5013 u103 103),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2198,(R (R Z6042 u16 16) u80 80),Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R Z7643 u24 24),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z593,Z4425,Z593,Z593⟩,⟨(R u93 Z1593 93),(R Z5286 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2302 45),(R Z6756 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4483 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1733,(R Z5333 u84 84),Z1733,Z1733⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6791 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z162,Z3683,Z162,Z162⟩,⟨Z1095,Z4777,Z1095,Z1095⟩,⟨Z1861,Z5488,Z1861,Z1861⟩,⟨(R u49 Z2529 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z320,Z4005,Z320,Z320⟩,⟨(R u93 Z1286 93),(R Z4938 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z5667,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2770,(R (R Z7458 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z511 u78 78),Z4234,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 Z1470 29),(R Z5201 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,(R (R Z6327 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z7673 u24 24),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4527,Z883,Z883⟩,⟨Z1763,(R Z5367 u84 84),Z1763,Z1763⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6840 u40 40),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3738,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1134,Z4808,Z1134,Z1134⟩,⟨(R u109 Z1906 109),Z5533,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z7272,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨Z1343,Z4960,Z1343,Z1343⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z544,Z4317,Z544,Z544⟩,⟨(R (R u93 Z1499 93) u125 125),Z5229,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2252 60),Z6534,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 Z3242 127),Z7748,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,(R Z4590 u103 103),Z959,Z959⟩,⟨(R Z1817 u103 103),Z5421,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2473,Z6864,Z2473,Z2473⟩⟩,⟨⟨(R u14 Z256 14),Z3821,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1171 u24 24),Z4840,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1956,Z5588,Z1956,Z1956⟩,⟨Z2626,(R (R Z7405 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z403 u80 80),Z4088,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1386,Z4986,Z1386,Z1386⟩,⟨Z2178,(R Z5823 u103 103),Z2178,Z2178⟩,⟨(R u60 Z2949 60),Z7532,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z564,Z4351,Z564,Z564⟩,⟨(R u29 Z1555 29),Z5259,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2281,(R Z6603 u40 40),Z2281,Z2281⟩,⟨Z3319,(R Z7797 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z998 28),Z4737,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1845,Z5449,Z1845,Z1845⟩,⟨(R u113 Z2510 113),(R Z6976 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1197,(R Z4877 u103 103),Z1197,Z1197⟩,⟨Z1993,Z5618,Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z472 14),Z4206,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u28 Z1419 28),Z5022,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2210,(R (R Z6234 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3009 60),(R Z7648 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4431,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5298,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,Z4494,Z768,Z768⟩,⟨Z1749,(R Z5341 u84 84),Z1749,Z1749⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6800,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z166,Z3707,Z166,Z166⟩,⟨(R Z1116 u24 24),(R Z4787 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1865,(R Z5513 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2549 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,⟨Z1304,(R Z4942 u84 84),Z1304,Z1304⟩,⟨(R u45 Z2089 45),(R Z5680 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u126 Z2780 126),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z522,(R Z4260 u84 84),Z522,Z522⟩,⟨(R u29 Z1477 29),Z5210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R (R Z6342 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7681 u24 24) u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,Z4532,Z908,Z908⟩,⟨Z1783,(R Z5375 u84 84),Z1783,Z1783⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6846,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z4817,Z1140,Z1140⟩,⟨Z1930,Z5537,Z1930,Z1930⟩,⟨(R u49 Z2589 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4070,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1355 u92 92),Z4968,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2159,(R Z5727 u103 103),Z2159,Z2159⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R Z7479 u16 16) u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z548,Z4323,Z548,Z548⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5237,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2257,Z6543,Z2257,Z2257⟩,⟨(R u127 Z3255 127),(R Z7758 u64 64),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R Z4623 u103 103),Z980,Z980⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R Z2483 u80 80),(R Z6873 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z263,Z3828,Z263,Z263⟩,⟨Z1177,Z4849,Z1177,Z1177⟩,⟨Z1962,Z5593,Z1962,Z1962⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z429 u13 13),Z4096,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1406,Z4996,Z1406,Z1406⟩,⟨Z2183,Z5978,Z2183,Z2183⟩,⟨(R Z2971 u62 62),(R (R Z7570 u24 24) u40 40),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z569,Z4378,Z569,Z569⟩,⟨(R u29 Z1567 29),Z5263,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2291 u124 124),Z6643,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,Z7820,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z4742,Z1005,Z1005⟩,⟨Z1849,Z5457,Z1849,Z1849⟩,⟨(R u113 Z2514 113),(R Z7008 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3982,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1229,Z4922,Z1229,Z1229⟩,⟨(R Z2000 u40 40),(R Z5626 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2726 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z483,Z4210,Z483,Z483⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z5030 u103 103),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨Z2217,(R (R Z6299 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u127 Z3042 127),(R (R Z7659 u24 24) u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4439 u103 103),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1656 u80 80),(R Z5316 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2318 109),Z6773,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),Z4517,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,(R Z5353 u84 84),Z1755,Z1755⟩,⟨Z2382,Z6811,Z2382,Z2382⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨(R Z1121 u24 24),(R Z4793 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1869,Z5521,Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R Z7180 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,(R Z4020 u103 103),Z343,Z343⟩,⟨Z1315,(R Z4947 u84 84),Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z5693,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2793 56),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z529,(R Z4269 u84 84),Z529,Z529⟩,⟨(R u93 Z1486 93),(R Z5214 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z6350,Z2244,Z2244⟩,⟨(R u126 Z3198 126),Z7735,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,Z4536,Z929,Z929⟩,⟨Z1791,(R (R Z5391 u84 84) u103 103),Z1791,Z1791⟩,⟨(R (R Z2458 u16 16) u64 64),Z6850,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,Z4827,Z1145,Z1145⟩,⟨(R Z1946 u40 40),Z5554,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2604 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z4075,Z386,Z386⟩,⟨(R Z1359 u92 92),Z4972,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2166,(R Z5753 u103 103),Z2166,Z2166⟩,⟨(R u113 Z2921 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4327,Z555,Z555⟩,⟨(R u93 Z1527 93),Z5241,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2262 60),Z6563,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7776,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u84 84),(R Z4630 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1832,Z5436,Z1832,Z1832⟩,⟨(R Z2487 u80 80),(R (R (R Z6934 u16 16) u24 24) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨Z1181,Z4853,Z1181,Z1181⟩,⟨Z1971,Z5601,Z1971,Z1971⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7417 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4103,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1410 u92 92),(R Z5004 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2187,(R Z5998 u40 40),Z2187,Z2187⟩,⟨(R u126 Z2989 126),Z7598,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u28 Z579 28),Z4402,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5278,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2297 45),(R Z6670 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R Z7836 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,⟨(R u29 Z1057 29),Z4746,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1853,Z5467,Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3990,Z309,Z309⟩,⟨(R (R Z1249 u84 84) u120 120),Z4926,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2067,Z5654,Z2067,Z2067⟩,⟨(R u56 Z2738 56),(R (R Z7446 u16 16) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z499,Z4216,Z499,Z499⟩,⟨(R u28 Z1427 28),Z5042,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2222,(R (R Z6311 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z3049 u124 124),(R (R Z7663 u24 24) u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4451,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5321 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2324 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31526 ok31526)
