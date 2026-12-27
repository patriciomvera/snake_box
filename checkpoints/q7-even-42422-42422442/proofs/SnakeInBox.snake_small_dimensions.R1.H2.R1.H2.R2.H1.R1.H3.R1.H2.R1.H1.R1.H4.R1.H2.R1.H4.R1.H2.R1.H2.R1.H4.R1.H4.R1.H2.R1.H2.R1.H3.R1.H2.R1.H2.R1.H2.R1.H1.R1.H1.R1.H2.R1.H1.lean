import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35127 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 108861181181966) (lf 57349)) (node (lf 127005875364007) (lf 954863187500105782) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1008898681950699560) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9298276029010826690656) (lf 7315693637) (lf 7315693637))) (node (node (lf 22541129293831) (lf 3506487) (lf 135249997512726) (lf 22541129293831)) (node (lf 8707709974640019669132) (lf 1135030259721961507) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 139649520484396) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 1130494776941264932) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3342697) (lf 15838576696) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 1144013269854748688) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098999269653364884) (lf 116560312827956) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329300533) (lf 1130533262801600592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302683) (lf 878294296917508126) (lf 17181802604) (lf 1302683)) (node (lf 4094074925) (lf 9150395795362336374814) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1144030862041055296) (lf 16980353237) (lf 16980353237)) (node (lf 66528440295481) (lf 1153052355618258952) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335435) (lf 3375377) (lf 17181032462) (lf 1335435)) (node (lf 57728185999369) (lf 116553870237760) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 9150593959243499175976) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 10402988040) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3178821) (lf 1153030367264423972) (lf 900812293645844612)) (node (lf 12819226767) (lf 1144050655733727352) (lf 12819226767) (lf 12819226767)) (node (lf 7449698319) (lf 918829986595995694) (lf 7449698319) (lf 7449698319)) (node (lf 139104127639725) (lf 891803996086911014) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 114362363281476) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 138546787123216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804653068487) (lf 900819985864589366) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 1130538761970434152) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14966579343) (lf 810740302842593320) (lf 14966579343) (lf 14966579343)) (node (lf 4228309023) (lf 7822338308443889827870) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 9371864833728054919240) (lf 15101321375) (lf 15101321375)) (node (lf 1024123) (lf 108861046964236) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 17181081620) (lf 10000343173)) (node (lf 7181017131) (lf 13423370312) (lf 7181017131) (lf 7181017131)) (node (lf 114912455598217) (lf 9371756731943835041836) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 936833944040112140) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167521805) (lf 3408207) (lf 1153030367398641702) (lf 5167521805)) (node (lf 7717953587) (lf 92363272028176) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 9371900848231422787630) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438291503) (lf 1269816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 30238650327059) (lf 3506559) (lf 114362497499206) (lf 30238650327059)) (node (lf 11511056563710617616424) (lf 1135030259721961488) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1007699) (lf 9371864823832450269238) (lf 1007699) (lf 1007699)) (node (lf 66528440148023) (lf 8559928836122088685576) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 55528894341157) (lf 954857684640227372) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028280) (lf 138549069316126) (lf 175926223028280) (lf 175926223028280)) (node (lf 17248821457) (lf 9150593979034708475980) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345131228) (lf 7305586271203111387150) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 7305793441184017317910) (lf 2617368583)) (node (lf 59926403915789) (lf 14228676692) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 109962706092076) (lf 1679437) (lf 1679437)) (node (lf 136904835915977) (lf 936833944174329870) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 17043571204103) (lf 3375457) (lf 1153056755678101542) (lf 17043571204103)) (node (lf 64325255864341) (lf 918829986595848208) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 100067638165556) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 1130533261996294212) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 116553869975568) (lf 130855843250256) (lf 12282159239)) (node (lf 1564851) (lf 7527046288075924013086) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9372080996614564446262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421719) (lf 7674737322161552801800) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368103) (lf 918833290969448500) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9371729708147047514152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 138552693194836) (lf 1990887) (lf 1990887)) (node (lf 9445881521099733975230) (lf 7674593210272011567118) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 1153030365788028942) (lf 548871)) (node (lf 8486322021408760414342) (lf 12215148598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 7822320299542938452008) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 139654620758136) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061023700435124228) (lf 3359035) (lf 91270471270436) (lf 9740061023700435124228)) (node (lf 61026049777679) (lf 1144037461594194016) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 8264952088618760306734) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1130512369127571492) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3309933) (lf 2097208) (lf 44531361882121)) (node (lf 31339772698647) (lf 954863182198259728) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 16846225512) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 156136825323532) (lf 89620801388574) (lf 17181884534) (lf 156136825323532)) (node (lf 8389107757) (lf 7527091324072197799966) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1144031961552699456) (lf 6510338135) (lf 6510338135)) (node (lf 1693419988264583224) (lf 1153003977374351372) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1089541) (lf 3358995) (lf 91269397528596) (lf 1089541)) (node (lf 128104447402149) (lf 123151745310784) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 138549740404776) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1130533257969762312) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3342661) (lf 135250937036836) (lf 9597722763)) (node (lf 131403384971407) (lf 774706000279355408) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920481182422974478) (lf 1116988373153087534) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 130307497500845) (lf 16845684774) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3556941829) (lf 3219847) (lf 9076734940747651481668) (lf 3556941829)) (node (lf 1107989974220062870) (lf 13690830864) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999917328870719638) (lf 1008906378532094006) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664330421) (lf 140754334613612) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1335331) (lf 918841537642201128) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 9371864810638310735902) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 138551887888456) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 1153035863212032012) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 90170020102166) (lf 11074117765)) (node (lf 11745468587) (lf 1008918473160097827) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 8264961094718503436332) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 1130533258238197772) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 8781587019075087368230) (lf 81000834017446539126980612)) (node (lf 16308936883) (lf 94562295316496) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 9150593962542034059310) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773452463) (lf 138004547862584) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 107213658325008) (lf 9076734941847163109446) (lf 47832447049751)) (node (lf 499755) (lf 17046683664) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 9371900852629469298742) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 1153011673687425032) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 9372080983420424912926) (lf 614467) (lf 614467)) (node (lf 942181) (lf 138552156323916) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 8781325797102559870990) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 108861718052886) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 1144030866671910996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535388872717) (lf 8265096202707324796972) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 140747891392526) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 25840603750411) (lf 3490145) (lf 936857579513495608) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 1116988373152940048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1008905279020466228) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 140750642962500) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 123158389325840) (lf 1153049061915164752) (lf 118208171532435)) (node (lf 1466539) (lf 9297933719155262193694) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 1135017065582231616) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 114358336749576) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 56628540137479) (lf 1008905283517022260) (lf 56628540137479) (lf 56628540137479)) (node (lf 125907840344261) (lf 8264952085320225423400) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 9372081013107238862932) (lf 1925315) (lf 1925315)) (node (lf 141304359002337) (lf 9076545759876487626766) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 9002947934765865107470) (lf 1204357)) (node (lf 22542605918217) (lf 1135007172595253302) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 8265060171711282511912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 698136016694919176) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205152083120300036) (lf 3350935) (lf 11006312484) (lf 9740205152083120300036)) (node (lf 11142328850567594852366) (lf 16644595832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 7527091332868290822190) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930162339885) (lf 1130531060825522212) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1225023080250851336) (lf 3482023) (lf 1108016358136594488) (lf 1225023080250851336)) (node (lf 65424633159703) (lf 1135007169977434128) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 9298167918430513791028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905641320629) (lf 16846274670) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302559) (lf 963859941058854942) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9371765731446508404766) (lf 16980091053) (lf 16980091053)) (node (lf 778327) (lf 1144037459110920256) (lf 778327) (lf 778327)) (node (lf 141303956300009) (lf 91268860657676) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630585349) (lf 3293463) (lf 108861583835156) (lf 4630585349)) (node (lf 11342749833) (lf 548928) (lf 11342749833) (lf 11342749833)) (node (lf 12101424440460528091144) (lf 95669054717996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986798663) (lf 140754333794312) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3293511) (lf 936839987327336486) (lf 13624270987)) (node (lf 11678351528) (lf 918821190502694928) (lf 11678351528) (lf 11678351528)) (node (lf 1712209) (lf 8265060175009817395246) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 1071947981182058534) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295408787) (lf 3441021) (lf 130855037943876) (lf 14295408787)) (node (lf 66524279136309) (lf 1008922871206674448) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 1144014369366474806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150688575524852891828) (lf 140754334695542) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 417827) (lf 13087604776) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 8265096220299510841420) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 135249326424076) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 91269531746326) (lf 13221798021)) (node (lf 15772016811) (lf 13690830915) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 9371765739143089799212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 57731139051561) (lf 140754333827084) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112159649513604) (lf 3359063) (lf 127554489745446) (lf 112159649513604)) (node (lf 8929043885775664726162) (lf 1008900880973791248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097864) (lf 138550143057966) (lf 15034097864) (lf 15034097864)) (node (lf 139654017663150) (lf 17180876856) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10256777044238822162438) (lf 98966985670672) (lf 134153707094086) (lf 10256777044238822162438)) (node (lf 1007679) (lf 6641584558137745408030) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 123157516910646) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 891787497708126216) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229469349) (lf 819750800632234030) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 94569274638376) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 9372081008709192351820) (lf 942147) (lf 942147)) (node (lf 14093884496544365527102) (lf 738668407972724750) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134610055) (lf 3408175) (lf 9076689879462610255894) (lf 10134610055)) (node (lf 130303739125925) (lf 1135024764781297750) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 9150548925446248644652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425576) (lf 16845537300) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3154370575) (lf 3195235) (lf 140750776483896) (lf 3154370575)) (node (lf 134702859460773) (lf 98960341893136) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 1144013269854847028) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306159669) (lf 1130531063107223622) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 118209782210711) (lf 1597456) (lf 1153055658985029712) (lf 118209782210711)) (node (lf 2056363) (lf 9150368773764572102686) (lf 2056363) (lf 2056363)) (node (lf 761941) (lf 13690830912) (lf 761941) (lf 761941)) (node (lf 9372063017957968363702) (lf 9076734907762302648328) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120682653817520134) (lf 13087703092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 7527091329569755938856) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 9371954913417183887446) (lf 1597603) (lf 1597603)) (node (lf 141304291885304) (lf 9529917454) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 129751902421006) (lf 1204359)) (node (lf 57727112241161) (lf 112161125400640) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 9371864816135868874792) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1130494775062216712) (lf 16443547845) (lf 16443547845))) (node (node (lf 11342520453) (lf 3473729) (lf 107763145932836) (lf 11342520453)) (node (lf 16040452267) (lf 17046683715) (lf 16040452267) (lf 16040452267)) (node (lf 5436399631) (lf 9150404811357684154414) (lf 5436399631) (lf 5436399631)) (node (lf 13429788191944845393964) (lf 140754334023716) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12013707411) (lf 3342709) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 135801968418983) (lf 116553870213136) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 139650057355316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028069) (lf 2097403) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1288081174635470862) (lf 1116982328389730334) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592303) (lf 1116979577060065310) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 1135043453861691456) (lf 778271) (lf 778271)) (node (lf 136905708437736) (lf 1062926485121597452) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 127553281785876) (lf 2483200005)) (node (lf 1044928033423917192) (lf 138549404860480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035271) (lf 7822230229749414133804) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 738675560435449868) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957195) (lf 3391821) (lf 7674728331454972461094) (lf 1140957195)) (node (lf 1409192) (lf 1134993975837704208) (lf 1409192) (lf 1409192)) (node (lf 5436416017) (lf 8265096203806836424750) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 138001863180344) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 3383707) (lf 1153049061109858372) (lf 14295670933)) (node (lf 35737953542185) (lf 1144030862041055248) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 8265060179407863906358) (lf 1007709) (lf 1007709)) (node (lf 69827109511255) (lf 8559919828922833928200) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1466531) (lf 810742501865848876) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9150593953745941037086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 9371900864724097204300) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719085) (lf 6051207674188580175886) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 891795194289520662) (lf 1543577607)) (node (lf 24741897609229) (lf 1144026466477916236) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1008900880973955116) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 85221681070094) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112161729912964) (lf 3391835) (lf 17181229094) (lf 112161729912964)) (node (lf 29140480991253) (lf 1144008871808172048) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 9372080992216517935150) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 1130517868833275972) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 4496818192) (lf 1153052359779008582) (lf 14429642899)) (node (lf 1548467) (lf 7527028273677414498334) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 136351656640566) (lf 2056403) (lf 2056403)) (node (lf 140204444672183) (lf 7674728314962298044424) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526040113757855906) (lf 11677491246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734143692805) (lf 8264925063722461151272) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990885) (lf 9150593983432754987092) (lf 1990885) (lf 1990885)) (node (lf 141304358887647) (lf 9076536752677232869390) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 127553416003606) (lf 13355901063)) (node (lf 12684992653) (lf 15033172035) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 9298167914032467279916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020815994978472) (lf 16845553686) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 86871016292486) (lf 3178857) (lf 1098992666072973368) (lf 86871016292486)) (node (lf 1098981675319574692) (lf 1008905279020367888) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 121510330671253) (lf 112162266251316) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867061) (lf 1130538759688732742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659209) (lf 138551552344080) (lf 135255500439656) (lf 10134659209)) (node (lf 4362575925) (lf 7527082316872943042590) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1008922871206674496) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 135249057988616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005338443943) (lf 1144013272338382900) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 9297978760649094119464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 9372062999808240975958) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634784) (lf 7305793436785970806798) (lf 141304157634784) (lf 141304157634784)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 8560181040999756775438) (lf 286725)) (node (lf 6715398561535624495238) (lf 963870386754863158) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5839069255) (lf 11274813480) (lf 5839069255) (lf 5839069255)) (node (lf 7315693605) (lf 9372063005305799114848) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133315338247) (lf 3178809) (lf 17181098006) (lf 40133315338247)) (node (lf 1433647) (lf 1135030262339436640) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9372062976718496792620) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 90170355810340) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 3178861) (lf 15972810808) (lf 9346855575561)) (node (lf 1499191) (lf 100059853537296) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 9298113875234985246772) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 1130537660848177232) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 774708756708950046) (lf 17181818990) (lf 1269907)) (node (lf 499765) (lf 9297969747952281223198) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 1008923970718318656) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 1153055654153191432) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597579) (lf 3408145) (lf 82473304375316) (lf 1597579)) (node (lf 10920940896786378440712) (lf 117653516083264) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120453641) (lf 9298167911833444024360) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 16845438984) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3195205) (lf 114360215797796) (lf 1138699)) (node (lf 16040583343) (lf 1144050657881211000) (lf 16040583343) (lf 16040583343)) (node (lf 7449665551) (lf 954858784151830574) (lf 7449665551) (lf 7449665551)) (node (lf 130307900154029) (lf 1130512369261789222) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 3424633) (lf 8560226106682844512324) (lf 1220629)) (node (lf 1107989974220161190) (lf 139646432968720) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976533143) (lf 918834384642506806) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641074869) (lf 140754334580840) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8191210140077751713934) (lf 819747502097350696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 8265060166213724373022) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 116561655005256) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 114358605185036) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 1153055654958497812) (lf 11074084997)) (node (lf 3154468875) (lf 1135017070347386952) (lf 3154468875) (lf 3154468875)) (node (lf 128106595131529) (lf 819749694476828716) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 10403020812) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3457359) (lf 114360350015526) (lf 42334217707533)) (node (lf 3691405331) (lf 1008898681950502928) (lf 3691405331) (lf 3691405331)) (node (lf 53331750363153) (lf 8265105211006091182126) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735087) (lf 2056248) (lf 8523735087) (lf 8523735087))) (node (node (lf 47832446984211) (lf 3539327) (lf 8560226107782356140102) (lf 47832446984211)) (node (lf 11511308765289750364200) (lf 1144037459110920208) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765696389844770111562) (lf 8265096208204882935862) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69826975260759) (lf 9076437670186895654920) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88253503491431971867082756) (lf 963864889196724268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223011896) (lf 139648580960286) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214564942032) (lf 9298167931624653324364) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131196) (lf 7674521152677973508110) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617434119) (lf 3375401) (lf 107762206408726) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 1117009266760155220) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 42336231399437) (lf 8265060173910305767468) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 10403037198) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 25840603766799) (lf 3408225) (lf 936856480001851448) (lf 25840603766799)) (node (lf 64324987297813) (lf 954858784151683088) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 900818886352961588) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 1130534361507938372) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 116559171977232) (lf 134154378182736) (lf 14429642887)) (node (lf 1564843) (lf 8264916051025648255006) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 918844280247222336) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 108860778528776) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724216359) (lf 918841538447507508) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 6715425583125804515368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 139652204838996) (lf 1892547) (lf 1892547)) (node (lf 9445881521099197104318) (lf 91268994875406) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 114358739402766) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 12214362166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 109962437656616) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906709733) (lf 139654889193596) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 8707610890496253411364) (lf 79791760605864921497911300)) (node (lf 11142112669538808283150) (lf 16643981347) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 98967723868206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 11007123492) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224988445433233416) (lf 3342701) (lf 1062977062656868408) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 1008906378532012048) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003799) (lf 9371909858729212428340) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434676557187076642734132) (lf 15838961772) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 156136825651220) (lf 900806791725080606) (lf 1153056760509939822) (lf 156136825651220)) (node (lf 1024061) (lf 100066161770526) (lf 1024061) (lf 1024061)) (node (lf 794719) (lf 15033172032) (lf 794719) (lf 794719)) (node (lf 1693419988264484920) (lf 738667308461096972) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 872488965) (lf 3277077) (lf 936830091722686484) (lf 872488965)) (node (lf 11342766217) (lf 123158389325888) (lf 11342766217) (lf 11342766217)) (node (lf 57729259970569) (lf 139649252048936) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1130534357481406472) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3162439) (lf 17181212708) (lf 11476770955)) (node (lf 131403384938639) (lf 810734797835190288) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054862) (lf 1144009971319963694) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104127393965) (lf 1044926383417786406) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704687637) (lf 3375485) (lf 1153035866970128452) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 1117004865827602448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 12214337590) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513108) (lf 140754334629998) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 11274616867) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 116558836432926) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 139651399532616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056435) (lf 127552744914956) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 8781388851895389683734) (lf 13221601413)) (node (lf 11611234443) (lf 1008918473160097859) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 100067101294636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 1130537656284774412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 3391829) (lf 9002947947960004640806) (lf 112711552835723)) (node (lf 12282388627) (lf 900814488306286608) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 9298167915131978907694) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 130852286480440) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10256632915856606773254) (lf 94562496643088) (lf 1153035867104346182) (lf 10256632915856606773254)) (node (lf 1007677) (lf 1135043453861691408) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 8265105215404137693238) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 7674593206973476683784) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413531813) (lf 1144008874291871788) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 6641602578033813061672) (lf 680003) (lf 680003)) (node (lf 827427) (lf 139651667968076) (lf 827427) (lf 827427)) (node (lf 2089087) (lf 9076473702282449567758) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 8560181045397803286550) (lf 10134560903)) (node (lf 11611234469) (lf 1008923970718318627) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162573) (lf 116559775957036) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 140754333843470) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497675) (lf 3514795) (lf 13288128568) (lf 2080497675)) (node (lf 99517816152213) (lf 1135002771930857488) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158293) (lf 12080119860) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 140754334285892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 286736) (lf 9003074071839315427408) (lf 118209782145171)) (node (lf 1466523) (lf 9371720695450234617886) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 1144024264971190336) (lf 794717) (lf 794717)) (node (lf 140204310192311) (lf 8560226073697495678984) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88858040197222780681601030) (lf 1008913530995081268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 98967321215016) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 123159664394326) (lf 1925283) (lf 1925283)) (node (lf 141304358969569) (lf 882783596854050830) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 9076734911060837531662) (lf 1335429)) (node (lf 57727112241189) (lf 1135014320695902262) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 112161460944936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 738675560167014408) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342520455) (lf 3375425) (lf 1062939679261130788) (lf 11342520455)) (node (lf 11142328850567594819598) (lf 16912769148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 7822239238048180518958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 1071946881670430756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250834952) (lf 3359091) (lf 140753461166136) (lf 1225023080250834952)) (node (lf 93694038668630720082395158) (lf 1144014369366392848) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 9371954894725486215220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664576213) (lf 16846323828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1288063580368977934) (lf 10940039198) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 138551150149804) (lf 918821190502973470) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523604055) (lf 16643981376) (lf 8523604055) (lf 8523604055)) (node (lf 141303956283625) (lf 1153012773467504652) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1409392645) (lf 3326231) (lf 114359142055956) (lf 1409392645)) (node (lf 15637749925) (lf 1597504) (lf 15637749925) (lf 15637749925)) (node (lf 114912455614661) (lf 9150368781461153497132) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 698136016963354636) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3342663) (lf 11140530214) (lf 13624500363)) (node (lf 11678351528) (lf 954849988058529808) (lf 11678351528) (lf 11678351528)) (node (lf 6510223437) (lf 112161863598126) (lf 6510223437) (lf 6510223437)) (node (lf 1135037413930401964) (lf 1130537658029604902) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117110136283283) (lf 3506557) (lf 134153572876356) (lf 117110136283283)) (node (lf 35737953558569) (lf 14227767312) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 109963377180726) (lf 778333) (lf 778333)) (node (lf 9298262528114529304756) (lf 6051162634893771505672) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351843) (lf 1135014319756378152) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 117658348077086) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 116561923440716) (lf 193520556818512) (lf 193520556818512)) (node (lf 14020088513050675216444) (lf 17181016076) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 8560036930209727168534) (lf 7231862348606289805445)) (node (lf 15771984011) (lf 13691805772) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 900814488306450476) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 738675560569667598) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891447050372) (lf 3424599) (lf 129753513033766) (lf 918828891447050372)) (node (lf 1482805) (lf 11543085072) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 139649654702126) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017630382) (lf 17181925432) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10256777044239291965446) (lf 107214463729680) (lf 135253218738246) (lf 10256777044239291965446)) (node (lf 417835) (lf 6715371534432717832222) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 9150593966940080570422) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 936823494652919816) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125905424130181) (lf 954858789453594670) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 6715398561528040243240) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 8265105231896812109908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 7305649321597894688782) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 114359276273686) (lf 11208351879)) (node (lf 12684992677) (lf 1144031966183538774) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 9371909854331165917228) (lf 114912724082885) (lf 114912724082885)) (node (lf 1049465172316979368) (lf 1130537656821645332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 3228003) (lf 13959299128) (lf 96217938911371)) (node (lf 134702859460757) (lf 900818886352863248) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 109963242962996) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415253) (lf 1130533262130511942) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145159) (lf 136352529055760) (lf 1153056758496673872) (lf 118209782145159)) (node (lf 2056347) (lf 9297942726354516951070) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 1117004865827602496) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 1153035862943596552) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120685952352403462) (lf 1116991674574110772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 8264961092519480180776) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 136353804124246) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157564759124410592) (lf 1071934784022183950) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 130851414065166) (lf 1335431)) (node (lf 31338833158153) (lf 112155286855744) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 116559507521576) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 85221278416904) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 3506497) (lf 1153029267752779812) (lf 13490004101)) (node (lf 12819226791) (lf 17047249022) (lf 12819226791) (lf 12819226791)) (node (lf 7449747471) (lf 9297978763947629002798) (lf 7449747471) (lf 7449747471)) (node (lf 110016824868412175078228012) (lf 91269867438118) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013723795) (lf 3162487) (lf 108864805060676) (lf 12013723795)) (node (lf 135801968418967) (lf 123151745286160) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 9298276004821570879540) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028053) (lf 1062977063663534184) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671546511) (lf 1134996726899245086) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 1134993975837982750) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 1144050653250650176) (lf 8523603999) (lf 8523603999)) (node (lf 140754200477928) (lf 1098955282677432332) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 129752305074196) (lf 4630683653)) (node (lf 1400875) (lf 138546787147840) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 8264952087519248678956) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 137998104985612) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020005387) (lf 3457357) (lf 107763280150566) (lf 3020005387)) (node (lf 1466419) (lf 1144001175226662928) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 116559910174766) (lf 6510223377) (lf 6510223377)) (node (lf 8523735147) (lf 108862053597240) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283269) (lf 3408255) (lf 1153051260133146692) (lf 117110136283269)) (node (lf 66524816023605) (lf 14362001424) (lf 66524816023605) (lf 66524816023605)) (node (lf 778323) (lf 112162400469046) (lf 778323) (lf 778323)) (node (lf 69827109511223) (lf 6051171642093026263048) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351717) (lf 878300894926897196) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 9298167906335885885470) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 8265105227498765598796) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719069) (lf 6124994650483552600078) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 936831191234314262) (lf 2617319431)) (node (lf 59926403964965) (lf 1144026468625399884) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 11543248940) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 882790748645785614) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3440987) (lf 8707908129171172032550) (lf 1171471)) (node (lf 64324987412501) (lf 810743593928343568) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 7379517383576880857140) (lf 16309199059) (lf 16309199059)) (node (lf 7852679251) (lf 13154607172) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671546503) (lf 109955995164688) (lf 1153055658313941062) (lf 10671546503)) (node (lf 1548459) (lf 92369580261406) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 138550679928886) (lf 1728667) (lf 1728667)) (node (lf 136905775440087) (lf 107761266884616) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412490009117514285188) (lf 1144009973803499566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 95668786282536) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 9298167936022699835476) (lf 1876163) (lf 1876163)) (node (lf 141304358887615) (lf 747675607227482126) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 129752439291926) (lf 13356032135)) (node (lf 15906349229) (lf 15033983072) (lf 15906349229) (lf 15906349229)) (node (lf 130305886871693) (lf 9371954890327439704108) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 1130534358420930582) (lf 1925227) (lf 1925227))) (node (node (lf 95667109314694) (lf 3211625) (lf 1107999865461932088) (lf 95667109314694)) (node (lf 1098981675319574676) (lf 12080021520) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134704470204565) (lf 9150503893848021368884) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306044981) (lf 140754334302278) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1237129) (lf 139648916504592) (lf 17181769832) (lf 1237129)) (node (lf 4362575917) (lf 7822230222052832739358) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 14227767360) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 17180983304) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 1144021519816441908) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 9371765736944066543656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 136354475212896) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 107761669537806) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 8707754993589701623822) (lf 155655)) (node (lf 8486322024707362447522) (lf 1008906383028650038) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 1134999473396121640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9372081019704308629600) (lf 7852564549) (lf 7852564549))) (node (node (lf 40133315338245) (lf 3211577) (lf 1153055655092715542) (lf 40133315338245)) (node (lf 61026049810471) (lf 1135030259721961539) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 9372080991117006307372) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 137999715598372) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 3195245) (lf 16375513144) (lf 44531361898509)) (node (lf 31339772796967) (lf 900819985864507408) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 9371900851529957670964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582389300) (lf 140754334384208) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269899) (lf 810737553727979550) (lf 135256305746036) (lf 1269899)) (node (lf 8389107765) (lf 9371756724247253647390) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232471756) (lf 14362001472) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1693419988264583272) (lf 639588116658765836) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1335443) (lf 3457297) (lf 738671706507608084) (lf 1335443)) (node (lf 11342766245) (lf 123151745286179) (lf 11342766245) (lf 11342766245)) (node (lf 57729259986953) (lf 9371954888128416448552) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1044920334828765192) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3227973) (lf 127554355527716) (lf 1006739467)) (node (lf 16040452239) (lf 1144052854756982908) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879407054918) (lf 1008901980485582894) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127590605) (lf 1130517866820010022) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941843) (lf 3449251) (lf 8707800059272789360708) (lf 3556941843)) (node (lf 1107989974220161174) (lf 954873077803057168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 954863182198341686) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 1130534364192292972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1843359) (lf 92369916002344) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 112160789856286) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 117661166649416) (lf 14967038111) (lf 14967038111)) (node (lf 1007731) (lf 9002947933666353479692) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 738672806019235862) (lf 13221568645)) (node (lf 7181033515) (lf 954875276826345507) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 7822239236948668891180) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 16845471756) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020005381) (lf 3539279) (lf 8560226090190170095654) (lf 3020005381)) (node (lf 12282405043) (lf 11274616848) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 117659421818926) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13503584176538450182190) (lf 127553751547960) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 30238650327047) (lf 1597475) (lf 8707800060372300988486) (lf 30238650327047)) (node (lf 11511308769138242388008) (lf 16643981328) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827037) (lf 116560447045686) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 738665109437841416) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274378863047984037892) (lf 11544059948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9298275992726942973982) (lf 565315) (lf 565315)) (node (lf 843877) (lf 9371954907919625748556) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 82472901722126) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764917767) (lf 3244331) (lf 8781532967083465801750) (lf 4764917767)) (node (lf 11068532857727317475340) (lf 1135023665269669972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551710733) (lf 112161729380396) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 16845488142) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080514063) (lf 3440993) (lf 13153894456) (lf 2080514063)) (node (lf 93089501971846011145191444) (lf 1008901980485435408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 918833285130879028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 116561319460880) (lf 135253889826896) (lf 14429905047)) (node (lf 1564827) (lf 94568603549726) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 13422362688) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 9002902895471056437256) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724199943) (lf 954862087988478004) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943859833552900) (lf 810740296198815784) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 9298276022413756923988) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 8560036925811680657422) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 8707800029585975410702) (lf 1106053)) (node (lf 1384489) (lf 13087719478) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 7822338313941447966760) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 698134917183275016) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205152082650513412) (lf 3473723) (lf 1153012775078117412) (lf 9740205152082650513412)) (node (lf 11142328850567594852390) (lf 16644333688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 9371756733043346669614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 16845668388) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389073414974177288) (lf 3285391) (lf 140753058463800) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 12214255632) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 123157382692916) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 16846258284) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 156136825651212) (lf 918841536971112478) (lf 1153056760912593012) (lf 156136825651212)) (node (lf 12685058221) (lf 9150404802561591132190) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1117015860944044096) (lf 8523620447) (lf 8523620447)) (node (lf 141303956300021) (lf 9002749775282748817420) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1409359877) (lf 3162391) (lf 9932570644) (lf 1409359877)) (node (lf 15637749927) (lf 524323) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 6715398563727063498796) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1130538755527983112) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3211591) (lf 8707908128071660404772) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 819741997224149008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407022094) (lf 109962840309806) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1135037413930598604) (lf 1130531060959739942) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10182981059645083369476) (lf 3391869) (lf 127556503011396) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 1135019264605519888) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 1116992771199598646) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9298276040563618513076) (lf 1130538762775740532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 319523) (lf 11275624488) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 9150539910550412492830) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 9298276015816687157320) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 129751768203276) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 7305658333195195957270) (lf 11074183301)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 9150404810258172526636) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 1130538755796418572) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3424597) (lf 9076734924254977064998) (lf 112711552835717)) (node (lf 16308953267) (lf 918828887084204048) (lf 16308953267) (lf 16308953267)) (node (lf 14027423944) (lf 9371954891426951331886) (lf 14027423944) (lf 14027423944)) (node (lf 1144045712696983726) (lf 134150821412920) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777031044682629126) (lf 107213926793232) (lf 127556637229126) (lf 10256777031044682629126)) (node (lf 516147) (lf 1144050653250650128) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 117659958689846) (lf 1810587) (lf 1810587)) (node (lf 113039213249465437307715638) (lf 91268592222216) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 95119098552453) (lf 1144021519279570988) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 7822194198753371848744) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 9298276018015710412876) (lf 942183) (lf 942183)) (node (lf 14093884496544902529086) (lf 1153003977508569102) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 8707754997987748134934) (lf 11208302727)) (node (lf 11611234445) (lf 14362894422) (lf 11611234445) (lf 11611234445)) (node (lf 59928551661581) (lf 9150539918246993887276) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 1130493676355878932) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 25840603750407) (lf 3539297) (lf 1062958370958917688) (lf 25840603750407)) (node (lf 134702322573477) (lf 1144009971319816208) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1116991671687970868) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 13288824902) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488007) (lf 1335312) (lf 1153051260938453072) (lf 100615985488007)) (node (lf 2056371) (lf 783713200876404766) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 954875276826345536) (lf 6241820749) (lf 6241820749)) (node (lf 135805189939383) (lf 8707800026287440527368) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952419553314) (lf 12080930868) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 9150395800859894513704) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 9150593984532266614870) (lf 1990851) (lf 1990851)) (node (lf 141304224751841) (lf 891790796243009550) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1153035863346249742) (lf 1597573)) (node (lf 31338833174537) (lf 1144014371850010678) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 9150503887250951602216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 1130493675550572552) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004103) (lf 3408193) (lf 1107975676205924388) (lf 13490004103)) (node (lf 11745452199) (lf 16913031292) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 8264961095818015064110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 1130537657895387172) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1543675923) (lf 3195253) (lf 140753863868472) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 109955995140112) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 136351522422836) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664576181) (lf 16846340214) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1288081172555022350) (lf 10603749406) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1564735) (lf 954849988058808350) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 16912449600) (lf 6376054815) (lf 6376054815)) (node (lf 1153058410315284712) (lf 936825693676175372) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 9002947938064399990804) (lf 2483134469)) (node (lf 128104447385737) (lf 136347495432227) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 9297942734051098345516) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 698139315498287116) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 1062940778772758566) (lf 7453250302387237781643)) (node (lf 1425580) (lf 10603446288) (lf 1425580) (lf 1425580)) (node (lf 5436448785) (lf 9150503890549486485550) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 140748629696550) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925125) (lf 3539325) (lf 135253084520516) (lf 12147925125)) (node (lf 66524816023607) (lf 1117009263874179088) (lf 66524816023607) (lf 66524816023607)) (node (lf 761939) (lf 9150485880549023481910) (lf 761939) (lf 761939)) (node (lf 9298276040562678857908) (lf 6124949611188743929864) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 9298122870339612098590) (lf 17114325151) (lf 17114325151)) (node (lf 193520556802128) (lf 9150539935839179931724) (lf 193520556802128) (lf 193520556802128)) (node (lf 14020088513050138345532) (lf 1153055654421626892) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8781397859094644441110) (lf 1105927)) (node (lf 8633859947400709554314) (lf 1117004870861127756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630859) (lf 918828887084367916) (lf 630859) (lf 630859)) (node (lf 13282196222757368004680) (lf 747682759824424974) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112161729912970) (lf 3490135) (lf 130853024677926) (lf 112161729912970)) (node (lf 31339638579237) (lf 1116987273641295888) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 9298276001523035996206) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 1130512371275055172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546515) (lf 100066497314832) (lf 17181491270) (lf 10671546515)) (node (lf 11585104751533025017898) (lf 756691603112132638) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 9298167919530025418806) (lf 1826971) (lf 1826971)) (node (lf 140204444672231) (lf 9127264264) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517413499013) (lf 1008901984982138926) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 7527055300772736909352) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 117661971955796) (lf 1892581) (lf 1892581)) (node (lf 141304358953199) (lf 90169483231246) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 9076734915458884042774) (lf 13355835527)) (node (lf 11611185293) (lf 15033172003) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323595) (lf 123156845821996) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150634525732254580904) (lf 1130512368188047382) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96217938911367) (lf 3309923) (lf 1044949469739221048) (lf 96217938911367)) (node (lf 134702322458773) (lf 918833285130780688) (lf 134702322458773) (lf 134702322458773)) (node (lf 117112149942421) (lf 9150485879449511854132) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415221) (lf 1130534361642156102) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7896026205551422750854) (lf 138549404860432) (lf 130857453863016) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 9371729702649489375262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 1135019264605519936) (lf 761933) (lf 761933)) (node (lf 9150697582724241866934) (lf 127552476479496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100617059377319) (lf 1135006073083625524) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377182341) (lf 100066832859176) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 138552827412566) (lf 1876069) (lf 1876069)) (node (lf 141304291885280) (lf 1107963581578018830) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 134149948997646) (lf 1597575)) (node (lf 57728185999397) (lf 116553870213155) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 117659019165736) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1130512367248523272) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111941) (lf 3522881) (lf 108862657576996) (lf 110512261111941)) (node (lf 11745419407) (lf 1135043456478969976) (lf 11745419407) (lf 11745419407)) (node (lf 7449698375) (lf 9371765740242601426990) (lf 7449698375) (lf 7449698375)) (node (lf 13429788191944442740780) (lf 137999849816102) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14161207443) (lf 3252619) (lf 9002902928456405270596) (lf 14161207443)) (node (lf 135802505322663) (lf 524304) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 9372062981116543303732) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028021) (lf 1130533264412213352) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14966579351) (lf 1144003926154002462) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 1144001175226941470) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 1144052852273938496) (lf 15101321431) (lf 15101321431)) (node (lf 140754200461544) (lf 140746884055052) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 130851816718356) (lf 4630814725)) (node (lf 3154485291) (lf 139648916504640) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 98967589650476) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1130511268005314572) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957189) (lf 3539277) (lf 7674737338654227218470) (lf 1140957189)) (node (lf 3691421747) (lf 810740295393411088) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 9150539919346505515054) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324271) (lf 138001997414456) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087049461892) (lf 3441023) (lf 1153055658179723332) (lf 954862087049461892)) (node (lf 66524279119913) (lf 15033171984) (lf 66524279119913) (lf 66524279119913)) (node (lf 778315) (lf 9150503894947532996662) (lf 778315) (lf 778315)) (node (lf 66528440279127) (lf 6124958618387998687240) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 29140078370853) (lf 819749701120606252) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 9371954882630858309662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 117661435084876) (lf 15101305041) (lf 15101305041)) (node (lf 141304224719037) (lf 675618013189423118) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 10066788374) (lf 4764803079)) (node (lf 59926403964941) (lf 1008922877850550356) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 1116987273641459756) (lf 15772246155) (lf 15772246155)) (node (lf 13282196222757367775272) (lf 1130511268139532302) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 17043571204107) (lf 3539291) (lf 1153049059096592422) (lf 17043571204107)) (node (lf 31339638464533) (lf 819750793317302288) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 7527091336166825705524) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395719213236274) (lf 16845930564) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282224791) (lf 112155286855696) (lf 127557308317776) (lf 12282224791)) (node (lf 1548443) (lf 9150341752166807830558) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 139650191573046) (lf 2056395) (lf 2056395)) (node (lf 136905775440055) (lf 9002893888271801679880) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526037914533249156) (lf 819754099167117364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412128261) (lf 9150368779262130241576) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 9371954912317672259668) (lf 1876131) (lf 1876131)) (node (lf 9445881521099734106334) (lf 7231871352502177021966) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7305658333200028598407) (lf 3408183) (lf 130851950936086) (lf 7305658333200028598407)) (node (lf 15906218125) (lf 1117015860944044067) (lf 15906218125) (lf 15906218125)) (node (lf 121510062301381) (lf 136350985551916) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 140747891458070) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988618) (lf 3228009) (lf 140751447654456) (lf 95668115988618)) (node (lf 1098977826827436180) (lf 1116991671687872528) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098999269653364932) (lf 9371864822732938641460) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528305913909) (lf 13959913552) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220745) (lf 139651063988240) (lf 130857722298476) (lf 1220745)) (node (lf 532541) (lf 8264952079822667284510) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 1117009263874179136) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393833) (lf 1153049057083326472) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875314855) (lf 100066497396790) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 900812289283194920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 138553498501216) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 9076680867865308987406) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286727) (lf 3326211) (lf 9076689875064563744782) (lf 286727)) (node (lf 8486285992611741450374) (lf 1008913531129298998) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 7527172394363048755240) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 138555109113976) (lf 7852564517) (lf 7852564517))) (node (node (lf 40134926016521) (lf 3277113) (lf 747687701855387684) (lf 40134926016521)) (node (lf 61026049810447) (lf 1135030264486920288) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 810743594733699118) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 891802896575283236) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 3244397) (lf 16509747256) (lf 44531361898505)) (node (lf 34638441930791) (lf 918834384642424848) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653250196) (lf 8265105214304626065460) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 112434676557187077582258228) (lf 15570526312) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 156134677839884) (lf 819744752982736926) (lf 17181868148) (lf 156134677839884)) (node (lf 499757) (lf 819741997895434270) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 1117010363385823296) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 82472767504396) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 90169885884436) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 123156241842240) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 136350717116456) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1130531058946473992) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3293509) (lf 129753378816036) (lf 2885787659)) (node (lf 96218744414351) (lf 1144052856904466556) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423588385046542) (lf 11677466670) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127590573) (lf 11141341222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704425491) (lf 3187075) (lf 9002947964452679057476) (lf 5704425491)) (node (lf 1107986125593821334) (lf 13422362640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951430) (lf 963870381587300406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461493) (lf 1130537662727225452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1835166) (lf 900827139132686376) (lf 1835166) (lf 1835166)) (node (lf 8523341871) (lf 9298077834343338311710) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 123158724870216) (lf 17114587295) (lf 17114587295)) (node (lf 2072827) (lf 9076734909961325903884) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 954875284275494988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 7896026213243641315372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 1130531059214909452) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167751181) (lf 3244369) (lf 8707800042780114944038) (lf 5167751181)) (node (lf 12148170899) (lf 810742494416699408) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 123156980039726) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773485231) (lf 138004279394360) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836371463) (lf 136350381572163) (lf 9002947965552190685254) (lf 47830836371463)) (node (lf 516157) (lf 16912449552) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9150539923744552026166) (lf 1810643) (lf 1810643)) (node (lf 69826975162455) (lf 90169080578056) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414891845003001860) (lf 1116999921515298860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 9372062969021915398174) (lf 581699) (lf 581699)) (node (lf 876645) (lf 136353133035596) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 8559964868217642598414) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 7674737329858134196246) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 1144030864524427348) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162629) (lf 9371864818334892130348) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 1130531059349127182) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3154255887) (lf 3473761) (lf 140750642249784) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 11677319184) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 954862082686713908) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1130538759554515012) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488019) (lf 123156241842192) (lf 17181573200) (lf 100615985488019)) (node (lf 2056383) (lf 9150359766565317345310) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1117002666804314176) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 1153030365385375752) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540203047) (lf 963869287243235380) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 7379508369780556333096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 9372062998708729348180) (lf 1990891) (lf 1990891)) (node (lf 141304359002361) (lf 8781397854696597929998) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8781587005880947834894) (lf 1138821)) (node (lf 31338833174565) (lf 1116992774085738550) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 7896125290236420390952) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 1130480481410842632) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205152083120300038) (lf 3506491) (lf 891802890870915108) (lf 9740205152083120300038)) (node (lf 11142328842320922066958) (lf 16643981379) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 819750793988456494) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1044925281758674980) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080250851340) (lf 3342703) (lf 1099008059235991608) (lf 1225023080250851340)) (node (lf 65424633258007) (lf 1116992771199516688) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248672326) (lf 9150593965840568942644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641320661) (lf 15973179502) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1279072875734794252) (lf 954852741804097566) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091061) (lf 9297978755151535980574) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 1135030259721961536) (lf 6510338079) (lf 6510338079)) (node (lf 136905775554793) (lf 1153011673955860492) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 107762072190996) (lf 2483101701)) (node (lf 128104447402121) (lf 1335360) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532530700077023300) (lf 7822203208151649861676) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449927719) (lf 140747891343368) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 3260743) (lf 1153049058962374692) (lf 11476787339)) (node (lf 11745468585) (lf 86865713807376) (lf 11745468585) (lf 11745468585)) (node (lf 12322920488879004368910) (lf 9371846805035894243374) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1135037413930598572) (lf 1130533259983028262) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147925139) (lf 3416479) (lf 129755526299716) (lf 12147925139)) (node (lf 31339772813353) (lf 1144026463994478608) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 1135007169977516086) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618382004) (lf 140753864188020) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 352291) (lf 11274838056) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 9298113863140357341214) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818524) (lf 9372081006510169096264) (lf 193520556818524) (lf 193520556818524)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 7674593214670058078230) (lf 13221666949)) (node (lf 11745452171) (lf 13691543628) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747592) (lf 9297978762848117375020) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500738633) (lf 140747891376140) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 94567463469188) (lf 3539285) (lf 1153035864956862502) (lf 94567463469188)) (node (lf 16308920467) (lf 954857684640038928) (lf 16308920467) (lf 16308920467)) (node (lf 15034097868) (lf 136351119769646) (lf 15034097868) (lf 15034097868)) (node (lf 131407344877742) (lf 138005084799032) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777044239291965458) (lf 95662008287248) (lf 130855172161606) (lf 10256777044239291965458)) (node (lf 516139) (lf 1144052852273938448) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 9371909859828724056118) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 1153012773199069192) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 99517145063557) (lf 810743601377476654) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 8264916056523206393896) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 9372062994310682837068) (lf 843843) (lf 843843)) (node (lf 14093884496544902398014) (lf 6125057700878335901710) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 8781541974282720559126) (lf 13355786375)) (node (lf 15906218155) (lf 1117010366271782998) (lf 15906218155) (lf 15906218155)) (node (lf 100344237589254090412032012) (lf 117659287601196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425608) (lf 137998641856532) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080497671) (lf 3162467) (lf 1107994367903711288) (lf 2080497671)) (node (lf 103915996881045) (lf 819754091852234768) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 1135006070465888308) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867123) (lf 16845946950) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118208171532423) (lf 548880) (lf 1153052360450097232) (lf 118208171532423)) (node (lf 1400987) (lf 95668115193886) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 1008918473160097856) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363734) (lf 9002947931467330224136) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88859811084653856798556166) (lf 12080144436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 819747495453573160) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 9298167937122211463254) (lf 1990819) (lf 1990819)) (node (lf 1157564759124410592) (lf 936826793187803150) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 127552879132686) (lf 1138823)) (node (lf 57728185999399) (lf 1144021519950659638) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 9298077839840896450600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 747682759421771784) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111943) (lf 3440961) (lf 140748494667812) (lf 110512261111943)) (node (lf 11745452175) (lf 17046986878) (lf 11745452175) (lf 11745452175)) (node (lf 7449747527) (lf 100067235512366) (lf 7449747527) (lf 7449747527)) (node (lf 13429720636300764741676) (lf 140748495478820) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10109185075051545919507) (lf 3277173) (lf 140753998102584) (lf 10109185075051545919507)) (node (lf 93696104730989123407855638) (lf 112155286831120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248573974) (lf 138550545711156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134706483601589) (lf 2097307) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288081174635470870) (lf 13087522846) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592311) (lf 10603724830) (lf 4362592311) (lf 4362592311)) (node (lf 1040479) (lf 17046683712) (lf 1040479) (lf 1040479)) (node (lf 140754200477940) (lf 9395699724) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 1153035863748902932) (lf 4630618117)) (node (lf 15637749897) (lf 138546787123235) (lf 15637749897) (lf 15637749897)) (node (lf 110514274869385) (lf 810742495222071340) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1130484879725854732) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3375437) (lf 140748628885542) (lf 1155085)) (node (lf 1425576) (lf 1116979577059786768) (lf 1425576) (lf 1425576)) (node (lf 6510223433) (lf 9371864819434403758126) (lf 6510223433) (lf 6510223433)) (node (lf 1135037413527748780) (lf 140754334040102) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408773) (lf 3359103) (lf 17181474884) (lf 14295408773)) (node (lf 66524279136297) (lf 1135023662652096528) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 7822338321638029361206) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 630578718380752904) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 1144019320927797406) (lf 123155906297886) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 141302345490641) (lf 9298113888429124780108) (lf 141302345490641) (lf 141302345490641)) (node (lf 114852565098911132447113276) (lf 81373390077966) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1153012774138593302) (lf 1006706695)) (node (lf 1417261) (lf 1135019269370642508) (lf 1417261) (lf 1417261)) (node (lf 876619) (lf 954857684640202796) (lf 876619) (lf 876619)) (node (lf 13282196222757368004648) (lf 1130494775464869902) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 918828891447050372) (lf 3359067) (lf 135251071254566) (lf 918828891447050372)) (node (lf 31339638579221) (lf 1135001672419213328) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 9372062977818008420398) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 936856485035114564) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 10939269136) (lf 1153051260267364422) (lf 12282159251)) (node (lf 1564861) (lf 7379454321087469649950) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 9371954895824997842998) (lf 1728715) (lf 1728715)) (node (lf 140204444672215) (lf 140746615619592) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 1008913530592428078) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 7822203205952626606120) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 123159530176596) (lf 1925349) (lf 1925349)) (node (lf 141304358953151) (lf 8560027918612425900046) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1153035863883120662) (lf 11208417415)) (node (lf 15906218149) (lf 15033720928) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 9150593961442522431532) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129196200) (lf 10403102742) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 783713206178758790) (lf 3342691) (lf 1062963868517138488) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 954862082686615568) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134705007206597) (lf 8265060178308352278580) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 1130537660177088582) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237141) (lf 138546787147792) (lf 134155988795496) (lf 1237141)) (node (lf 1548349) (lf 810734798640676894) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 1144026463994478656) (lf 1024093) (lf 1024093)) (node (lf 9372063017957162926262) (lf 130851011411976) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 96218610196615) (lf 1135014320561684532) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172896167502018) (lf 9150404808059149271080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 139652339056726) (lf 7315726437) (lf 7315726437)) (node (lf 141304291852512) (lf 140747018272782) (lf 141304291852512) (lf 141304291852512))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 135249460641806) (lf 1204363)) (node (lf 57727112224777) (lf 116559171977280) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 123156577386536) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 936833943771676680) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490266249) (lf 3547567) (lf 8781541981979301953572) (lf 13490266249)) (node (lf 16040452263) (lf 1135043458626453624) (lf 16040452263) (lf 16040452263)) (node (lf 5033746447) (lf 900815587818078254) (lf 5033746447) (lf 5033746447)) (node (lf 139104127639757) (lf 1130511269750145062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161436819) (lf 3277175) (lf 1153030369411907652) (lf 14161436819)) (node (lf 135801968320663) (lf 136347495432208) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 9372080995515052818484) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205973) (lf 1130537662458789992) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12819095695) (lf 774711505823563816) (lf 12819095695) (lf 12819095695)) (node (lf 4228309039) (lf 109961766567966) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 112163608428616) (lf 17114603743) (lf 17114603743)) (node (lf 2056315) (lf 107761535320076) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 134150351650836) (lf 9463472261)) (node (lf 3020251147) (lf 139646432993344) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035269) (lf 9297969755648862617644) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 1130512367516958732) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020038157) (lf 3359055) (lf 108862791794726) (lf 3020038157)) (node (lf 3557187603) (lf 819747494782369808) (lf 3557187603) (lf 3557187603)) (node (lf 44535388905489) (lf 9298113871936450363438) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735143) (lf 114357464334392) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 3473791) (lf 1153056757691367492) (lf 1237015)) (node (lf 66524816023593) (lf 1117015860944044048) (lf 66524816023593) (lf 66524816023593)) (node (lf 680011) (lf 9298077847537477845046) (lf 680011) (lf 680011)) (node (lf 66528440279095) (lf 639585917635510280) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 29140078338053) (lf 94568939257900) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028284) (lf 136350046027806) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821469) (lf 123158993305676) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653501) (lf 7231799294908138962958) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543626759) (lf 3309863) (lf 140747555143702) (lf 1543626759)) (node (lf 59927477723173) (lf 14228414548) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053954476615417994) (lf 1135001672419377196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282196222757233557544) (lf 1130512367651176462) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1140973579) (lf 3318163) (lf 1153055656166457382) (lf 1140973579)) (node (lf 64325255864357) (lf 95661806960656) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 8264961099116549947444) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 1130531062973005892) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429708439) (lf 112163272884240) (lf 129756331606096) (lf 14429708439)) (node (lf 2056381) (lf 7379472335485979164702) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 9298276005921082507318) (lf 1663131) (lf 1663131)) (node (lf 136905775308983) (lf 1153029265873731592) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412526040113556504708) (lf 98966985769012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 9297942731852075089960) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 136353669906516) (lf 1925351) (lf 1925351)) (node (lf 9445881521099734106302) (lf 7305658328797149446158) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122313) (lf 3424567) (lf 134150485868566) (lf 1122313)) (node (lf 130303739076749) (lf 1117015860944044099) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 138550008840236) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 747687708499165220) (lf 7315742763) (lf 7315742763))) (node (node (lf 95668115988614) (lf 3309929) (lf 15570108472) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 1135006070465789968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 990909030104334484) (lf 8265096207105371308084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329300565) (lf 16846028880) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10067542152) (lf 756694358199435294) (lf 135255768875116) (lf 10067542152)) (node (lf 8389140541) (lf 98966650126366) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1135023662652096576) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393785) (lf 1153051256106614792) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100617059360903) (lf 918834390481076278) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 918826688061112360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 139653010145376) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 7674737325460087685134) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p35127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x395e14e8fcc910f24344434203a3fe1184267400986060424040808300b2016c02e805700aa001c00080091cae3efc8338fc120c2413414e81b50416080c2ea85df0c42191c31e822520e241ac82390590bfa1e0432d88fb1002213c0e2825704c2492c8364fbf8606016402d805700aa3efc827905524493efe1818fbf1fa7016c02c90509f7f016402b80550c9248948378fbe9caf042402e8e572282395c7e98ff8a0070f340d98051004d3fe602d805d217d3f7626c85609fa7395c00483030102020c02e805700aa001c00081b51fba082c10185d50bbe1884323863d1f9a3fe48039003044a3f4c7f685fd0f02196c47d8801109e071412b8261200a492e23f86b09fbb395c14e92209caf0024181810900b6015c02a924b244a395c7e68fe09caf0c0c9128fcd1fba395c72a8433079e2ff420885d50bbe148c28e92530ac211cc22f800f07f5494e2de847d0995492e92580090212016c92990c2a4ab10d442b525380b6015c7f183cf060601540cd80f9159647ec007801f02ea148c28e90bb08662ff42ea83fb08fa49467548560a49f48cc32d524b8212015c925924d853a402a925c64900120a74924c05700aa2ff42198ffaa467491447d506f88662ff2829c61d00a20fea453c8df114d002600483030102020c02c805b00ba01548299249209a06d410582030c8e190c31e822520e241bc835904724664162924c3030012414c02c805b00aa4894828524780fe05fa829d0531f9a4882922c929109d48ce3c08808a443017402b9000a0a70154912805b00ae3f8c7e6c19b01f92d5e21c88578c762ff2404c6230bf6001c00092210cb6030c48081c50537202442b40b5830a02d214ac29b052a0dd2004c30300122d5c7e681a5099d2d5e084805b00ba015c5ab90531ffe0a7485e505380aa2ff432490c296af0f54084805b00fe01542288b5721853f36004905300ae016426785c11f9a016402d829d20ad414e0048177099e17042de85b9099a0f54181805b00ba015c03f805520a611349198b571fbd48ce02d805d053a4302829c05500b60c0c82980571fc60f5418180810106015c03f80552466490e06082251fe23edc9218fd4a0a747ec14e80f91596007c0ba851d1d6e1582565c0b101f100261ea83030212016402d805d00ae01fc02a8acb001241540cd815f20a63ffc8e3c3cf082141567e1829d209d414e0cd815f238e3f82004c1a509a211841ea80810106016402d805d00ae01fc02a8009000249149238fbb209a0a9421c905520a617ec31183e11147228c40088fb0cb1491e1d88181053a068c2d291c6a48b0f5402d805700fe01540cd815f1fc6471e91981f9045a48a42264acb817e2b2a5fec3cf08252b2e1818109016e2b2c0d34b57845a48ca565c57b07aa0204041805b00ba015c03f8055159612341e8845b01f23ffc7f081b50c920824209822d08a12b2e2638acb055e2ff45ab837d238d2b2e629837d159548ce0da9232a4730f3c91c524385ba4822920c2ed0c361b8c3995233841218f4324844c908348cc420523f894e24fe4078846902b205442048c3927e230a91ec6810d953efe14e8fbea4771ea410586430c8e1f9291cc649082548de3238208a46b06d410548bf917e48ce49c88e0a46304c409b8026a45f179c396522d8afe13fa915c58b0ad6129c40a88bea4530f3c20b5227879e192420b5225836a192410552238af6131c246481f923a207a910c62323fd487e6df87e91b91487649c88be905724344154907923a241a90dc6df0e5548666fe86ab18e9485e2bd848ca42b15f41c792138f4e1f1a908c9291145483e324820891a324e4468520da3ae238a407c80f118521ae497886a902b205447085b0a41746bc47148d5901a234a440c8d511d62202904c009000e000430483e1038e481e45388df10a948162c18492a40721e44928838a403238c41bc80b106e062a3efc7a90fbd47fe00480010bf60f8432d91fd914624a447d51fb8302061407c51f98df20e143d951f78d021aba8fac879124a24c28f9c6390cdd19e62ea87708cef19dc2ea8678a3e317842f386caa3df17542eb86caa3db204449951eba33a24aa8eec38323b947a61b482aca3cf06dc0dc8374a3cb116c2b051e38f4e0e4435587c8a3771e848dd51e180d2028400780f8a3bf01c407c51dd8f4215dc37c87b2a37b0e5c8de51db901e209408751d9912a475e4978836a3ab47041dd51d3912a21de4978876a3a30f441e98560a39b135c2894b5f819a07541404acb95962d7c8e691c6a39f048c3768500a39b03945af51cb858a47128e4c0e5238f16648d551c584920e341ba51c38aee062a8e0d1af112946fe0e582b6a37b0af418b51bb8aee1eca8dcc61907f946de42686d3924e2162368c6d10bbe1b4a07ec0fd002e03fa477c943113b0eec409c81311391ff63fe88ef0ba524fe488893e90e7244443951b587661fc2437c93910dd46ce26c8500a363073c11c51af925e24b28d6c06901f146ae1cd91a9877e469e0cc91a59126468e49c8840a34306648cfc941109323ac424519d927224da8cdc3bf233324dc49c8892a32f0e6441ec37d077e02fc44d818d1023204441e5195817e06340879193906e24bc41143c38b1616c21e0c3c3068e0f028c8c56b06fa062a8c7c58f0736065a2dac459091516ce2da85330b65) (ReplayFast.packedGroup 6 0x35e00f80d6a5c306b402d92778c6649da048c6810d61023e047800101214b7e21a866ea5bb0f1401883e2a5b71a0436752d98c6e1b3a95fd2bf0d594b5e36f87b90e554b568eb8842a5a709441ba52d1835a18cc18881f0a59f18f4966c22d0ce14b2e0d6863503e121660d6830903e221644938817011d4b26027817e9203240443052b386121e0c170925125654b1e13c826d06e94b1646f885ea587154424552c18d5e4afe2f3872aa4cb1dc436385f28a5f0f3c21b92648a5b14b42a7852ea47301ec91c52bd89b214aa95dc6df0c3217ca95cd2b902a146e61e691b8920322444808656a57320bc45752b7a542017447f881b811a0ca646f881a864f0c9c1b08328a4a706ac92952b58e560b2435b52b3835a4aca935c1ad042a07bc935808ca56718a403181f0881f0f3c20752b1835a045418481f1255f0544956c85d105f2434417430180ea104a17ec30106b20bf2955d19f032d483e03d920ea553057c2d2852a987f30fc6778389186d30fe1bf837906f630fa39ac54b0a8a0ebc3f0472f8736163c92146b78e6a176439746b38d6e175c35952a786be0d5c3f487e2a54b131c2bd849490db244443652a38df21bf46bf52a18c4e196a94fc61d03bd13d627a8560a53b02a4067529b8dbe1cb294cc6df0c321cb294bc3ab06414a562f78026a51f4a3c8ae52938c2a122435b52918c2a47da7d7cfaf0f063eaa0e2c1ab006a09840e2528fa2c61e0c879528d8152034a3bbc7a90f4e1fca3b9c7730bc21dda105c64704154a2e07d824b01520a02944c3cd0af215ec1ff5287862e24f443fc92510fd4a1631f87d50ee14a0e3b8876f063e14a2940c0a901a149fe0c280d0a4fb136c37549159252245293dc0a901f149e60db824b004d49de18581f0a4eb006c2f947db85461f6c3665273a30a1e0c8834917921a245a938c2c506e949be3bf90fea4db06d432185f2a4d71b4c40b5269a4d22bfc37b8af6a4d31be437e8b36909f213c4948818926f1b4c47c48c9926e24e446452678032395a739cecf05ba39ca466c9251199499602283fca4c717cc3d586e50ac1498631b8670a4bf002c42689270ff524b61cc83ba901724b440588e30b5d248e4988789101b203449143e1878a0f82455c927115549762a6855f0919496e0d581c48f631e843d852598c6e19ba370c7ab0dc1495e1e285fb084e0f82370c6e10ac1494e16e85fd0072071a928c34310b2249c441524d8e521f12925c4550ace11ba924c15f0b4a068a06cc5a7076a1f8a06ac0d5001e0362921d04d0b5d48862bf83e7091948263d485a30ed61f828ffc3a501e206627dfc3991f7d41c639287130be541ae1bf85690b1241962d8904d877e412e47488eb1135411e3d385810e361f227ffc5131fbf235442247c78b061f1a7e9c7a70f8a1f1c36f86130be53f2602783f8900320643ffc00b10021ffa20bc079082d3f1e3d4874f0fc2153c3754fb98b621f4473dd19d11c1105e1e785250c8a105a101c3b30fc903fe30783f6801317f40e2400780120164003805d20d102061d787de800f0024084805920e600247e9800900b2015c7e28009000e0202041c6cf0d020a02040c05500ae016410180fb016202bc00f800f01fe06840cf864917fa10cc1e7841723f606d41038225244a0204041807f02fe3ffc3b586d11cf6412c823906484070a7414f8fc8800f1924004805900aa3f7c9129061000e0f3c20b907920ba1dec3c09083210217043b587f6800f01540da86491fbe081c112906100120204041805900ae001c00082031f8e3ee4311906a840701547ef80ff0c922ff42199061001201641019078a08f007c00780550c920f3c20b81a51ffe0c6428d83750ac2411c2bf84cea08f007c007813d05a60e3c90484610b09080e0048081010601640d290630c46080a7ffc3250a560b1426c813c9fbf0a74004805900ae3f12004c10900b6017402b805500123f7c7ff904721793f7e004805b00ba015c8268fdf033643042e081a6a0df13cc27b8560a0db16a40d3506b8bfa196c47d8801109e0714833c25705694136004904d244141860da863d045a081a82ac22504e60ac2826c055208f066c14e80fe9f9b18343384e57803e03e2004ce570212016c00490c2901315fc24840099cae016c02b80091fc5104639187988013395c1e780090212020402c805b00ae01fc02a819b1f9a03e45658b5723f60a84007801f004210444049047082e191485990d10f02435a823c165209a2d4c2b185bd0b322fcc40ac815032920265ab83cf04720abc823904d082e41840ba441180aa066c07c8021003e003c7e682a505422d5c72b83cf0102020c02d906720aa105c20881750baa19142198323058a077486a90d1217620248445055833605948239054a0cf01540cd80f90042003c7e682a116ae395c1e7805b00fe08e4157904720aa059420b90618baa19140ef9059858a0c8a82ac055033603e400f91fb159605d4826c5230a3a4942823c5bd034d3efe1bf83be9caf395c3248fbea00f43cc8ae878122c9401692288849caf395c084805700aa49349124ff9871e0e440ef4fbf879e01540b284169caf19247df8e5724913efe32483cf00aa3efc20b4fc19f82407a7dfce570c923efa7e0d0170f023fc27dfc0810106015c0b281b500aa3efc10447e58f521f927dfc1772485)) (q (ReplayFast.packedGroup 6 0x1c342f9486790da219a9c9c5af10d2238a9c8c2c505ed4e3e3238206a71b0b3493e522784a217ca84fc6130f39197e32f806d214608ac8fc9227213d4e2e391872107fd4e2627d83fea70f47bc93053858c6e4e0e3058670a6c3119c92b465f9faa197c24c90a28cbf4d8432f843d2139197e32f8fd4a6bb0ebc1ba465fa6ba197a9c0d1f10ef14dfe2be87c0a6fb17dc32a535da1124d747ea53778c8248a2982c06326094d769ae806126c210dc20c90a521224ddc184817b20914dee2bc84fea6ef4ddc84c53798af6122a9bbc62903e21b4c47c9264826704cc09053758bf21e0c32d524d806e49329b9c60507c54dc6022936f8c1e0fea854c50d21514db6117806d01414dae31c878f26354da61658120a6cf15fc9b2c4ff0aae12329b1c22b00da47e29b0cfd526aa197e85184992139197632f85c50cb94d7e47c8654a6bb4244852935b842e42229acc4fb23714d5603791c6a62b18dc33952cd82fa140295dc7750ede0eb495bc5a70345427e24c849b213d4abe22d80b49d133a1c7448560a507052c417800aa4df201442f526b8c1619ca932c5fb0cb149362349256a49718541fd523b8c6e19dc33987eb23dd48de8f79258a3f30a7c8dec643040d20ae415800a882b18ec20a51958ad616ba08ed1d1023924e631f9264925f191c941492780b649aa492c425256d216610a8858923f0e1c8ca491d8c5248da489c067255d24460da923a921b0f349aa48f78c6e24a247ac30b2629172e03185ca91e7182c96648eb879a4aea474c77d24dd00260d5800891bf1e9c92648dd8966492a3dbc7a10f6d07260d581c8838706ac0e141c78356071a1efc3c507bd0f961e283e491b70cb48de41f3835a07ca0f5c1ad03d510161e3840483df06b40f741ed835a07b23e6c7a30f991f4e3d187d28f9f1e8c3e748d98f4247e23d9c7a10f651ed63d087b48fa31e8c3e8489f8f1a236a425c89f109520fe44f883e904f227c413489191d623a2401c8911005201e4488806903b224440e480591be2012458c8df116120c646f88309177244445d48b5922222d2412c911104921e6492887890d324bc4344865925e219245cc92f11711b7649c86dc911724e444541179272045a43dc93910f5235e486891e9053247441448c7923a231a3fdc9270ff51b7648986dc8ba723dc2e9488f91ea174a446c8f30ba5150e46e85429117235c2a1486991b2150a1aac88f06a9219e446835490cb222c1aa424790ce091a414c865048d200e4348246822f20a408b400b9006002a3fdc7fb00152016402800a900f201c00552c18f72184c96053578c82103a965c06725950c061e78300a53f06cc94f527d8f5649f20e2c60303894a9e2cf92a6a493060492447c78f4e1f1a8ffc59923fd494e10e92529f930f347e44ff983663fe207fc3cd01fd04860c181208dd71eac3754255836e09523eec7a90fb91f863d487e08fc71ea43f14207836a081a102c1b50409117e1e8845e83bf06cc0ef41dd836607720ecc1b303b1076e0d981da87f30f341fc43ff879a0ffa346c7ad0d191f163d387c48f871e9c3e147c18f4e1f0220ac3cf08290b460dc82d089cb0f4c27241a38302068a3e4c7a70f9146ee1c591ba87f70f341fd43f7879a0fda18fc077063d4c8e3229322a0c301cc8305209875e482206cc7a901b1489603d9224a0a70f3482951e38b06478a9aac48107f54d4e1b4836306454d4626c8526a69f0554013534d8fee1c6c3fa534b80da06d4115829d040d4d2621b8bfca68f19145fe534580de2ff29a1c06f268319045fe52f58c2a4bd299fc2b7238a0ae28e5c3ab239521864488860a60b085c982533d88b61242419c6d90a1a0c4441952d78c7e4b5a49bc9370cb14ba62d18202a567085c959483382a21d2c974883291a7150c4698512a46f085c3c09277126e196a18fc1b5063e48da416c82d11f14cee27788e3119724bc46553398062023299bc191034d4cd68ec83b8823b1b842b0811d09c913e613e82b889eb13e427a5333835a0a240f743e3878a0f8a0f8c1ad03e14c160d6862926094cc61c78374a65f18fc96d52d78faa1dba105c077036a0c7c10548db8c264b5a469c8d3124a236a996c07524514cae34093298faa1b2a993c6830ac14c9603d9226a5e714849795323879e01e42928414a563018c95853218afe140298ac21500b618cc3bf93149f7316347dc4929846e19ca482c92912094c7e185925124ed4abe188850d255e4b2a444c93911120d5296fc63b25bd0a6614c8374a63b0e3417f531b8dbe1dba048c60b01214c662f386cea62f018c31992b088270f3c31d843d0825483e0da920ea62b49dc36c93138e964ba443045078ebe0c9a281c5030a8e141a988c75f0a590ff61e683fca61f175c367530d8aae1544293530b8bb21dba984c151114220b6493882ca60f011c09e45cb8b961714982c30903e14bd61e6804b25e94c0e31e8670a4ef06b493b5301a58e0ae297fc67d0d2d4bf62848772a5f704540a852f9833603e2830c29d20c14bde2f185e5004d4b1696288b0a5eb12241fd4487890e11e42b052df8c1e4b7a979c51b0ac106860d080f8a5e31d3c2f952ef8f721fc2976c319063a0dd2975c4350ce54ba6448892091e324a447885d2841306d4104491b924e246a973c0a901f54b9602380ab04da033a971c5d90ce1) (q (ReplayFast.packedGroup 6 0x3b0472a843d1d0e3bb49b190611e1e128c7314e87841a3a9c10794ed1d15395610694f51d82182c9b680a100d201bc7438e551d4223dc2518eb09d0f0834107860b29da23dc7438e5309463a4aa7ac20d29ee53d476054f78c1618f404d8672a9eb010c745820f1d4d53c6a788f06a9e7111c05054f1841a53b4745821d1d8153be36582aca9db010ca3954eb8c164f12a74c183030a17a42f58026a9cf18fc367547384ee51caa72c40108994bae31d92eaa9c71844119867285670ab415954e1807e0282a6fc183030a06d403d8026a8830a9407e4101853a04029e0c59b033139862fb82190cb104060c2818100e60402720c57707161ed2719c07b2781387e2bb87b49c2315dca204e0d9c22383408181051c3d383670681071c8138467088e3302123982995c181034d20ae9958fd2825b20ac096526d8d020d941b5860b270a49b43a98324a9bb1d5c29354db8c6a4ac2a6ccedb1e0e107477654c78c2a011422094c6a9af039471954d582ca1d7c19252d98d024b62a69c183030a0f340228026a97f05940bf522fa45e1aba9fec35d06d618f4114867127fa52fc38e804d05f55346776841f1db5533e3f386caa99b18dc36554cb80ba1012a64c615298d4a560c181850bda4a52a63c47f07f5531610d808ca987106433952f78306061497b46b58bbe1ad2a60c30b17c5023e04781c4a92b163ca4a54bf830606140ed81b30bb6009aa5ec39b0779237e2c0838f11bd52ee324807b27cd52e6063818ca96f04e40bf54b58c2a184c27e54b38b4a1d7c0b8852a86270e5c189887f877a21fc44b54b18f5a52be343856082df05a40b78026a95b136427f54ab879a0f4424554a98e2a1c9c2f954a78bc2175439854a588a2112431d9228a94715aca49540f8746503aa50c56b292648342d7549f8976162ca4ec56b2926526e90685b0904f16cc087882711d952662038446a92f155c2a8852aa92b0664134c8410b5d0996134834904c9524e1c380bf031952461da87f6a28713442475123a2463dac20f9142a91f10a42138f7ca27344ac7af842d2271519e1bd9466a91b0ecca45c7570b461f82a3cc4d7111534d60fa832699eb1daca3c4cdb9a6a33d419a8cda9a6b0cec1968d34a9131ce48e654878b3e1faca42c3b30fc5520e361829087770eeca40d1990f9d51fe437828aa8fb1384090547b8a8e14aaa3cc165064951de1d4859b0fa151d643c82e6a8e7185c0ed542b824650aaa38c6e509c904663738118a82f1e24a0b87cea8db51b4148546f8eb21f82a36c84910e951ae0f1828aa81f1634a07546987461f3aa33c23d04cd47d638191f488e3115423854658fda518e38e87c4a8c3167c3f2545f8d1e1f220ffc1ff252d5176402888ea8b70e74a18c5932861516637691baa8af0e743e75455926a506aa29c3850e061ecaa28c1bb0d1e0a02464c4d70e7213c446487cea86b15f41c8859f0fd20ebc90987e10fc61a84a1a54098b2a0ea439c94092835513e8de8326a89b0b1417d544b8e3650f2a24c5510921511e30a83fca88b1cdc09f8326a88707ec1905441877647043da543f8aae1242a1ec3910fda15f43e2543b827214028fac38523ea1ecaa1cc87f108950de30c83faa86b18fc7e9543389ba0482467c83f119d50c639c87cea85f072c17c542d89b214a2a15c6ed05f550a60f183148b5722442d5493f927e12aa9c0c63f2701509e1d491a10f9d5096322840ea8471b0c3e84df38e761d246f951f5a3ea0ba2a10c7d1118612aaa0fc4d909f950762b786f70f6550462cb9410a8371bdc8dd5419a3d61ecaa0bc80d127950562018516a8271d243e754118746503e39d87cea81b0af4444540b8256063aa04d1eb0f9d4c568f79314a80f22ec41d54058c8a4d12a01c7370f9d500622f8560a49713f4027924aa7ff04fc39b8324a7fb18440ec53fb904a211a9fcc61127ef010c0ed52eb8c1e4baa802d3d105be40129fac63503dd4cc6398872b058a4cc208cc11905a14e5e0399396811f2154194808f01194fce2cf87e0a7e301d49a0537389da4dca8dec07323794c662f09318a7df01240ed53ed91260efa9edc61d27b522064408512a7d70ca404553e98dc60b429f3c61d00a24ea29f2c207239608229f1c04d0c360bd40ee53e180960fe29efc61d00a20ffa9eec895077909563448254811f001c04753db80a20ff2973c29d25cd21f6144887ca5f301c497c53d98c1e10fc4865359809e4d62486c04b12194f0e30793c2a4ab01ec92a53d185be4f429ebc60d0f2619ba9eac07910ad4f4e30483e0a78f18ec9e353d18c0e071a9e7c13905f54f3622c868ca7970b141925005a00a0d0a9e4c283124d4f1e21c8300a78b18ec33953ab80ee4eaa9e1c43507f54f0632482069147228c1f053bf80760b740e353bd80c60c240f853bb8c3607729dcc03d083a071c91992a0a76f0b141d58324a76b151429553b3827246ca9d8c15902414ebe30881daa75b182492d920707c54eae31e86112753082410381dd2396076a9d3c61d03b94e96022844101414e8e30e81daa74309d40ed441380de104a9cfd245038d4e76037843d01414e6e022844301414e662e084d090fb18a410c81ee892b21f418b448f891e152424a53978556190c91a51bd855646f2854d0a92091495e47d9211096a495a7eac1150295197e32f8fd4a72b) (ReplayFast.packedGroup 6 0x519ea3395d790da20eaae3d5d72b8e3082aebc33f0666354aaead3bf1a71574e9df8cb0aba3475c8e155cf896a043a03bc077040d51fe1cc8fbf047a51fc44955cd8e560beaae5c0fb256d57264378834ab8f0cd45f955c5a3b20efaab6c57f2ad946a6072859923514fb68d193ecab8722541e049118416244403992b6ab8317549875397a72e244403b81a2ab7f31d46638399047a3efc936828cab7b0b14a1551bfa37e0bf2addc6d303d9489e1b4835b06de489aadcc36906b60be2adbc0f3004d56d6227847f089956ce07a81f7055956c6336879cab5f0b2437555998cce5662ad6c397077d56aea8381a6ab2729dcac955a985921c447e355a78f6a5696aa28934ab470abc18f82aca5d31d5c97455a1a3825402acfc2c7004d56762d3815b0345566e53d9596ab331c843cc55958b4e5652acbc38d238a479c16485f2ab2b05dc0d1559394f617caac8c57f07ce54ec27e546da3fe0e94a364389871215cc34987b512662044a5c558f8dda0bfaaadc7692ab556363d482030ac21914372851b0ee9562e12782aca44f479c9138374a75f01249d755838732560aac4c3972a99561e03a844cab0b47641e05583872e3252ac0c2c906e955fe0718198832705240c94db1a77e36c2abec5d90baa1dd2abdd52d05fd55e61ba91e7049a17ca608d3bf182155de37285f2aaeb01a495b557388a2111c0379228aae353f499780d8aadf0d4c146556d87ce122aab5c89523ae55a6a9a8c74aacf03942cc8198aacb53f4a7380d8aac71ae4ab0c5a7076a1f92aafc2032abb1b242f9555b8ec617caaacc5952a9111c625a8470aaaf09349e65555872e4752aa9d1bb02461bb428155518b2a0662aa7c39b033155361de954b912a475c9df554981ca46aaaa3c6c72799551640983beaa870eb41ba5541849a1a329d0c049274154fe0a4953d8b2a065aa9dc557091554e609c8502aa6f0e5c1df889523ae54d62bb9492aa670b140ae8324aa630f9c281552f8be654841008322aa5b0da4140552b85d60a02a94c6f311e1549e09191c2aa4b0a0412482b6aa4706ec13255218ea61d742f953b985760bea936c86f11253ee63d18fb89cc3089c936408f8c52398201ac035011d4eae30493b8845308a49d5485980b621628e6c589239950be311937c99eb0ebc67a54278b36509a9d6c38d285d21f602d887c8f4b00f49d646dd8f4a1b72123c1af048d200e0d78802905306bc414551f870e52e2a8dc59b2a35504e1d19412a9e30e3ca7854c987165322973c07325cd4f4e01e93d29d4308b475053f580ce4fd2a29c06923f54dce2b79452a4e700ec9b948f38c7a23ca882d2730efa1e0488241df8c2e077a93ac61924e9537e1e794dea74701449d153f9846a4fe29b8c44326e14a7e028929ea97315d4a5c551d8aea0ef48ec94b8aa370ea43e7542b871615dc8eb91af031650ac8dd5519871e04e439482faaa2f07d494b54138b26504aa8ac59f075e1f82a89c37b077154462b89492aa1f166c8d1919d032e0c343e753bf8aea4efaa86c58d0b5d542e3918500aa130b248e25507875a0b140ae94f5256e0c9415587592a0b1fe406c55038b124652721ce451c8615827ffcfff032d540619983c0a89f169c1da87e502ba513c95b53fb83324fec088412d814a00cc09654ff8b5e39ee73d87cea9fb169c1da87e0a9f711542b68542a9f315142a7943b8e4650eaa7bd04b0b6153d60ae83ad064153c638e87c2a9db0dfca0e54c98aee06329fec7570f2d4f9e35587c6a77f03040c6493f8b321f843ee83950d7224fc0cc52f18eaa4bc29c4c7771e094ade1da92b6a6db01b411580a084ff010c118947283bf012413f81de890b11dc2428560a60f067c1d980fca57f166491f819481af011c06b9306a4eb013c9c4526d80da191c9f350618d023c3e32086ca9ddb184c95f4ecb801a2ff274dcf0b04ee185c1ae836b1d360bec0ec4ec58b521fd249bc93703dd3aee365875728493ac638d87c49d5701c40ba4e939e16011c7494ea79dda3b6c20d8efc9cff182473f4e8b82f614aa73fc03d1cfd3a2601e860924b53a1e00e927490571a041ae854d105539fe1f0920724b5398e21f94c8903739fc40d8854905720ac7314e7f8c124efa731c55506ca0dac2ad86eb0f721f8272cc5fb07c1389621994c89c3710cc10242b38c821b3a102c47f20a504060248e8680f73c2c70d807b02023954709410182021ae403d820d04ee51cc006836f06ca47ec159410180f6395410681011c2618dc340860b06ba0dac0d9947304ee013400a81d90d5e52a417d410180f6389475882151d9501ee03d820d1e1e18f48fc829f003a01dc936820480f70834750810100f651cc0248e83001a39fc92e84391cc6128c776407b8c16083431e86710202389472c8e8900f6483c3af92289d13157c2aa854d0ab63a2272cce8b0aaa083431e855b1cb201ec907922902ca14aa72cce250436040472c4e899cb2086c72984a31d11396675d84a31cb13a6e02694729d070144a394e259caa388270dcf0b1caa388478382211d81385e7418e251c2e085c70d4e7f84ee185c9fe86b29c2739fc7098e17041e386a749c1851d253a0e7538eaa9cff3a0c10d82151cfd3a0e74d82111d053aae76282191d353a9e11082151d553a8631e926a9d2709f40674e878c2e09fc0ed4e55a9e2)))) (q (q (ReplayFast.packedGroup 6 0x1c741c7930f199a541c63d823d017e0df41df9197112a158c43587c90d1e099aa83c37d0e3a478caed8dc4a61f0a3404187e729e255c40d346898e42074417e42a78c7e4c3a146cb631bf9020e5b1963501060a343448dff058a0e3c15381a6a72f5714a8842a7875606040ae94f506ea0a9c95b4689858a3814a838cf506fa2eecaac8dee851b020c1628b632c6a4e5ca8c828d2c625654162838f034e0ebc0c080d929fa0dd434494e6851b2d8cb1a8083272e56541c793e7051a33346e2962d86fa0e64aedd5c5277d0a36aca828d034d572696a93be851b0df41d7838f058a06040ae94f501b253f42d391e706ea4adc0f086470d721a2411d91bd1492072c9d6856305ee52a409189d703160e64ae4828ca35716548d555958fee069c1d782c5071e06040ae94f506ea4adc05795daa72f020c1628b632c6a381466583af19ea0df41cc8def265658bc1df838d11260dd48d1886f047658b2524d1d11fa5020e5248082a69f4b54ab3408396c658d40419397269e37f446f95951aae31ec6ee839706fa58f2acad34f07660e3c0d380d929fa1b2415292492b2a1dd4164871505f558f61dc91d92a214d3e524934eac7756dcaca5629839e0bf29a7c7f9078222548eb837d2c7258a41c787f705724d3cb1d87b905f558a68eb8a8506fa4efc435838f2c52318c39480bf150158ee1e0889523ae0df4b1c8a85071e0ecc99591e7269e1ee434f86a52c760bf2b1cc123027258e2b1dc2c705920da499581cf044a069cb08c3b30b4e47442f995b70d920ab29a7ca8506fa0e3c1d9932b23ce1f24394961106ea093c14b934f05ee048cb1cc18b030e15c405f8c68a69f4cac0e781a70b4e567495b91d1269d58461c787c926560da416382ed2a8e069c1c783b323ce169c8e894a90d9207e4ab082ad0c7256dc04c8238aa1321ac8eb838f18ea3b4405f8a850e5204e4540539794920e345b1963501064e5ca849589a7ce548e1be8d512b1236faa84cb632c6a020c70283b3034e4caca849610a72f0df43fb83b30ff209245b182af2b8e0f0444a91d7277e4cac8e2838d04ae36fc90c91e30e520bb4b1d408381060ad2768cc752a22375a542c5830b0258a2540c7c905fa1a3ca91491192224e5cab042c38e5254c2041cb632c6a0e340418e051aae380c3fb93e7066a0df46e2954b0781020e0d382b703960834b1c838d16c60364a7e85a7076a4e5c31f82c311be4f9c524808294970cd4ae295d49493354419a8dfa81070df4ac183b9112622548eb93bf2ba657546d88a49149615c40c68083216d0b0e0c083b501b253f431f85a7272e0df4ac18d5515022a147008ccb066a24b44498895216e475c0418f9d031a4b1c2b185710592376ca73877503871364a58408383ca425c768838d04ae0b4c05b80b9017a070c42687fb0586222411d8082ac73560c1be83bf112a475c3fc82b7039658e41be83bf112a475c9df8b63243d58e61c691e30d561ca4b1c963bac760a02b1cc36905ee048cb1c818aac7702dc0c696398ae2375ab1bc363050158d63d487a71c0958ce0fa94f4ac63333463d8ddd0ae2465ab17ce05199631e467a8399047a37bc1df8893234621bcb16d5dd17760574a7a92b703c2036c145562b834e06040ae94f5075a0dd41928647049a3a1c103551d86fa5472b14c37d1b624efca888c62ac4f0df49df56258ae20632b10c3bd11264674a085569992a508e2cb9422aa6f4efc6e055278a661f3a5b1d5272ad20dfca9b82c52c420e745b156238736559ab10c7af2a6e55a4b0f8bb72a0e37fab0fc37f239155ae1ce956b077d54dea93837f18ea54dc6a8561d82c61024296561b912658668d1956696c72d8c1df5403a556546a5b1c3ab112622548d1919d23ae500c5b1859b27ff546c9ff8196a807224c8ce83ab02ba500ab0bc5470aae124ab0ac3b1249157de09c82c72bed584e1cb95c4ac1305ec95b81a6abcf06e4acf5527aa4e55a41ce82832bcd56ae1ce9608a8070c942cb9402aa4f549c6ff559b8f6a47b4a6455278f5e55a4a9395ab072e3542a93d5690f52583c1bf83bf112a549c0d354498a8a5122a93d1d706fe549c3d7956907661ea40c091c505925844afd96130d921b1cacd56138f520e341d9818123ce1ebc53d95a2ac23169c1d987f9290a53f436482a524921dd2b07d32b239555a666395691f7d58168d7945923ae58148e1560d8f5a09341ba560b871a075c39082f8aaff166cabf5609925624d4a87889cac0f056c9a755e786fe0efc2bb838d04ae2254af391d7235e53249df91bb0f6a029c2ff95e8aba301a405055bf83c21ae4adf5569912a475cae89568ac0b048c8df55d1aba2331ab01d5c523855746b018fbf02460dfcae88894ac073efc44a91af28b246fab00c17d05f957fe1cc829324da3efaafec895077d57ee0eb872105f9476e8ed8846abf357d4201853f0a312d8ea9a8b62989354d462455f782aa50caafac4b90806129aaf9d583077d57c60a485952bdf0ee4af6d1a5032d57ae05b8808abd319fc401890b0d2d579e44a88930f4250ac15d8888850b0d4c1428314abcb0e940cc55e383060b1c8e255e18aee0e2caec818aab4706041da87a9238a0b1c12485a701b255843fc878d2bbe56dcad181a2ab6f03d4adb55df83aa04d417e55dd81c60e94aa855db80e603eaaecd1ed2375) (ReplayFast.packedGroup 6 0x5a0e01f936ca7830ea49e0413b87e604ec91656818afe124c2ab8504acff10649e9567da3b2544ab3dc5e10ce1562e2f1863f2b16009a14cc1810f520a6406c5679880e113ab3bc397077159d6308860d05f959ce2f385df0ee959c626c966f87ce48b2b36c4b91b4d59ae30986aeacd323bc3e856678b461f928d0d4770752166c8d0566580d249eab31d1ef03b5598630b86aeaa5f0b1439087112a5d4b4e3d692d2acbf13642bf83e709f905b62ef86ae82cf05b40b38026acbb0b14b19565b8742559a187c3a30b36546c1878196ab031eacac04bcf979e57646114fdd8afe3f7212ac0af04a959662c187c70d3e5812b2bc6df0cf21caab2ac4e10ac1594e1bd83beaca307841904d39875a34e2b27d19928254fbeb2693ef05ed4ffe2cd83a9234646749ff546f875e51bab26c2f70c360bea0cec19d02393df61d68f7caa870b14aa1564b80fe0442aebd19d2a35099eaeb8266ac5304d4b14545d873a0efa0f3c1e703ca5172b24c3a72845591e2d281a2ac8b0574b21c75906494e5e1be839d272d2a1ea9a8a86ac8347048dd5483874e039ca41563f8afe122ab1ec5a502e2068ab1dc39f074e355ab1cc6470ee12006400808cabb35764a9a5635abae098aac4c83f2b11464e05f9192977b0e941d38bbcac630e849a7562f8ab2152c27f4f3f82123cfab15c5a723a13d3e31b8f4eac4312d4b1056258e82135c7ffc5951ffd5886073810eac270df4b1254218b2e508247ec90711f9583e0b081feac0b1e9ca7e80d90b4e18fc52455fdaafe21244a09422ab8f178c2f486caab5b1cec6a854038e6e04fca0152e38c724b8c3b8418981820622ad4c38b277d566e17b9459ab3620fc49a9458ab471ce4a13559b82463f6e1c591c29f773f6c1868fbaab2f137c3a887112b5d0c7e18f9560a5570ea42cd92ab28ed020e0418d8a9ec310747b05595858a0c82abac06b2ae91f361c587cca88702dca21558f871615dcacd5589926a1edaab8c72b05f155a693086711e9f18e43f24a4b94963d3aaafc6f7230d39a67348e2f0206393a718ced31e46088471842078c8e01cc103552d8c721dc2a2ac38b238620fca2a5193a992464c08555198b2a0ea4a098149255554261d3943085d70bac1ba5507a5b64a2aa2fc12302fd510e40894c8a71f0e2cb02535f80da4e3a987c06d04113df60b6944290e70ecc4394e9b8eb253f26f7c3b1238934e63af81710649318e1df889318234674a1145738ae611ac3da4bbb8ffa4d7a525cf4904263df2488c2c52c16472c3d58dee8f9b470c8dd81232b1d1a762d383b512211a661bf87b2851b1dac3f24271a77e524c631408384e20df4041839d051a0efca84889484e309c41578271051a1a6438e91e3071e1e9c0418a4b058a472c17c854d28be3a6a138c28d0d321c748f1808304e2072c5dd82fc84e30a3434c871d23c6020c525837d0e3a0e3c16282f923c61e9c1ce83bf112622548d191d72ba655fc34e868f04e23a6c1ba83ad0f991a7638e838f058a0bec091869c94970df41ce83bf112a475c5258c110666548a34cc083051a0e3c3e587f727ce1a645ddc13902460df41ce83bf177622548eb85711b612eee1ce8bba974720dc44a47cda77e2e8a34ec38f0f92158c0c54699851a1e9c3e6960f051a0e3c3e682c505ee072c17d87270e2a1e9cb1545c78d3a171c34c47cd8f9a0abc146838f01061f2cae387f72b11292e1be95d48f9b0a3404187cb261e1fdc1ce838f03960bdc9f38a4b0576541c3e64a4b9aa6325469c837d277e292c8ec892c8f9b0e743e6833506fa0efc8ec95368f9b0e741e08893112a46748eb87cd2a31541e1c781cb05ee0aec05b8a830d56541c0608d38aa0f54b419a9506aa5b0f0444a91d72a5a0df4ae9552d878222548eb8893073a1f361be887b233a1e8ca9b88890e760a143e6552786fa5532a8cc39d19921cec1be95270319541e0608dc0a61f020cae383c1112646741ce95690782224c8ce839d2a0e4c3c66455078782039c449886f233a0e74a8381e30d860a4aa83cc21261f1cec0484def858a472c1d587ad2a5d31ee3918b6382720bf2543d5111bb52a0e1c6952d05ed2a061ce83352c411cd6449919d0123165c3e7408381061cd45418a87012231ec1bd838f0e3a02fc540889516c6355c16282fb05f258e40dd883b10da098c1a783be96c71c740488c7b15022254542c37b2b592a0605f837b071e475c4358a852c722a02543c0830e6a2a0c0488b632c6a2a1cb078d56950f1c748f18dc506fa584c9df4091871e1c743f394f10f8a15142c19485150e02443ce4a878e3a0e3c3f387c50a8a52141d986c70d9256a4a7886a72b252a0e39a808316c638141d98a83058a1d64192815d034d2a0e5b18d55072e1cd4702808306fa37bcafe8c79017e2a1c54191d710d658e49df95112926370c6ed85630e4653e4281850105fa187426d81bb04ca098c347823b2a8e4bc4aaf51978d92080a6f7cb630e6a38145438a83010658d40d383b32bc637bc39095fb2bbe58ea6f7c3b30302568c439c6c90d8e565a39ac08316c6465c16288730e3a0e3ca8c82fb02461cd46668ddd06fa0e642b88bbbab8a062a39ac7e70eb21cd43e248739c0a332c1d78cf50eb20e646f78325064605740f08bbb01c6577442391a310e6224c1458349077d465eac18083051a)) (q (ReplayFast.packedGroup 6 0xc4c39b95610d721b24914926f03363fb47a88107094949be1e3926ead170cec6a9563d8b4a4af2ad6ca771b1602fc1c395ad077e22548eb8187024622644128893233a3544b43817f02be58f2b43c07f013e59b4089563d9bfe504c6f555ad872e0e746ab4a7794ee069aa91d1a3233a4f04a3b80db2d9d29de15a82710106362ca9196bb14ee3432acec09f02fd29de05f838714f629da149c387104620948eb886b1132061c1df83c105ba0a4a53bc1f514ee37ec19d83c1112a475c0c3812302ba53d495b82cb2b6e55ae04c817eaa470e1c6ff839d0b2e0efc449919d28ae1cdcab541c18382307aa5cc25d11113b469ca92f0838307047688d8b1aa20e5c1c380832a2633dcae294b8aa27354419695228b9f02fc1c383972a2622548eb8187005a224c43d82bd2c7a236c0928315035e08fc02c808d1032205c3ff86d30b9e07ba768c1a7056a0ec40c082710b06070405f87a71da256b42d380d929fa0a94364959d24924adc3ba922902f61b7c37287c1090a158423d847508925a1aad6cdfb1bfe362c1c3945d112622548ce91d7292614ccad694569da30ad4138858303824e5476880d929fa1b24363874f2b253b466ff80bf070e362ca2e889523ae061c76881230e365b0428091b30f2e198c26d8778a72b160c9ca41c18382035405f968aada7364419d8e02ada31c6c3cb41c18382069ab67c6b905595b3606c82a52d97057495b41c1856a07d405f8271010629ec68681c102ba53d469a81b906b25b2c6fd8f9d8676362a0e0cd0d14f60eac0fa82832d9a06042c1846106061e9c7ce90b702ba53d482f835906d20b3403187c70f8a07ac35281df0912216c998909721ce484427381c1037e0f92b66c1f502ba53d469a81b906b25b2e3ae82d4ad931dcc32556c78dbe1dc2b5bc57508e1098e05f8262a72b1a9438c87c0851b0ebc14642d58b061f1c3e2869f0d4a4e52131d6b7112a544c16a8262ad8b1bc437d85d2ad8718ec2f956c18e361e72b5fc71b0f815af619d832d19923254b5dc7e71d3558f605f91d72d6e14e4a494867801a03ea131c0bf070e524c0c3853904c50b5e1d6963c84c70b7416b886704c50b561c082d4ad730e641d38d90ac7758ec64a83a319995ade1c391d710d621940c396b585b2098a937c06724de4fd2b59c6ed236509c60d382711bf955ae0ae8d3498b30cec1968d5298470e2c6114a878596545a436c3992a2509c61388c1e85530a9415a4271ad3215dc1388c591bf60cec46c91c10782362a138d6992ad60aa41c585770f42020c1c9818110da1ea41da8d8b1aa20e5c1e082bd1126225488b888923ae46bc543823b238609c48dd857f06ea048c37685012b7f137426d82d08553362c1968d5084ab0aa412a556b875a057443685a70eb21f9469a83272b7e362a436c38b1bfe55ac6c542d5906a20ec444886d06a60b54131528787461d249439412ad6304940948806a45f184c91756afa3ba37eaa27c759289d5ab61d49566ad5718440ee56a9859a1c3c93e56a782fa1142149c34f04c50a3e149834f051d5a963af81650a0e38cc29656a3acde155c91056a18dda1e5a5e7cc1f1bfa2f3c6a8487f90fe236a8faca2b144e35bc6bc92f107e21c7cb404bcf979e020c1c982b706ee47d4b4c569b8e3e1c3caae51f581065a6c15e87a104ae0a0c2bb91f4abd3010c0bf55a18c1a1ccaa9fcca51992560ca3ac3b928a347048ee5439a386425c889c2e3237531a638f879c979f307c5e78dfc98930e0c2b8812b03152f3e041969b056e2f3c66f8d29070a15dc1e0889523ae46bc62495d5238653249b991bb0f6a092409180b71a861bb48894bcf834e0adc5e7943905712a1e6348d792cfa2a1aa1cd4390fe91ec61c287b128a20b9aa1cc181076209243d483750576095c3d080832d360a0c2bb838b2d3247d66c583972cee224c44a888923ae46bcad494c923761ed405c87012bd1444e3479112a22f15dc09591f498b3316488b8d8ca74f0e84a9f51178df25762889d68105020fcc1f881dc979f307c6fe80832d36069c15b8bcf22260a661d8829901b253f415286e7256e05541685113810634341c291150df237ec6ff8d8b28ba165c4498797233a1cdca2b4c798c721de241cc051274d0b9641c887905c9308e8eb91af23860b848dd4bf38292165418b9439032d2f3e3768bf3179e35440418bf30dda5a6c6118d1118f2363c15e81bd07020e5c7fbc3b923a60b9a611c0832d361bb4b4c8385057a308c62c95a12375308e0de953528ea20e25f9c6ed0106069c15b8ff717d230046118bf3070a0cb41cb96409fef020cb4d83b10492060476983750dc64fa408d801120be4eec84b8ff7216e445c6a84ff7a41e0a7414f90f11fee128c88951178622084c88b910d0f1e5a7e306872cad3b0dfcb20d64107715a6eb4d8cdf067234a2b4dc32f066633a2901d20305d1572e08d801f0032572ab4cc0831a195a5e38f85f2ab1302dc2bb838b2b125322b4ac02100260342b49c5510919575e1e983cd09f91c2e024804705ed1c1eaeb88928b931c2c2e487069f2b3e547a981031fdd5576363955cad23190c365444ba4f601d4034844aad1f402c7d181031ed15a3617d804d05f15a2e2678fa9096a36fa069c017001a034aa87d50f10695a262cd83a9032d5a1eb368fa2ad0b0e3c39485810f91) (q (ReplayFast.packedGroup 6 0x4a4004818c851f0e0c0ae828f13ae5af41e0889523ae3124ae9831319710a3e0ae92b701b65aec1c183b50f5206048f383990f1221e49df95371802293419d85810772224c44a886f10ee0d4c44b828f11b61f2435086a72ab5236e37687b90e4a0b9c17481bb0246236a147d2b701b60a3a46dc7d52ab609343468281016229dc0bf4897876a1ea40c091e71fda484a43cc3992b891e261cc815d256e036cb5d83830b4e06043d491e30b061bb48e883bf0626224c44a889710de475c4068c491bb20cec14787370f110d4e1a982bb2ca20a2a3d8d3e90f0f007c00c80fa8013095c05b80b90502201411d8855111207140048f1a86ab06048f3815b02aa4fa41ba92c7049609ac93c923101320fcc0294313a56e478c35593e7076a1ea40c091e70e4a0c4c19381fb044a4a2a189c7d52aae556a147d561051e0c9a136c7572579079e0f381a6848b1d643f241e7810634346fe81c1029e29f41c187a103ce1fe4122826d2992470c05b8d8b2b060efc4498895235e387c8dd868f0dda0b6c444823b050208cc3cc426da3ae2254af98d8a848b56b41c180830e6e1e3412293bf2992470c05b8123062609b4ac182bd0f420e0c1df8893112a21ec44491af11b608ec70f813f0d1e05fc118828084db0ed43d4818123ce28ac6bc826d1add0c4e1da87a90302479c0418a071a865754136c50326420fc4adf960d25e109161c191d7112a0914af98ca4848b3efc6c541e78f420e0c0a781c104ae020ca7e873704da098ca9f83132992470c05b80b9017a04941aa82bd073e1e1c1df8893112a21ec4448877235e0c540d7823b048a1ec48ee87010dea29fc0f34787857a0e0c5128a291b1a1be48ee892b126221ec43c880d062a0c5c173878700c6497c00443559aa6514464a43138706475c41f8895126a24b48ee8d8c84db53f43d083830106360c11d826f049a09b418991d71022225464a82bd06aa0e5c6944313ab5a1e841c193bf2386048c8fa9583077e224c44a8889235e0c4a694c39f1949325664a8fbf1a51360ea7e874f076a1ea40c083752b960b4253ec0831a1a053c0e082430ff21d64ab0815d256e0c9c0fd81fd044a541a121c303029e064406c94fd1d361d8c0ae92b701b6090c6fe42a787ce1342121c6b90106090c37c82a71f3a4452153c2a70e59090e1c18cc914fe29f46c683991f7e57fc449889510de475c6c182912992470c82f8243017a04940319282a46758c49df4fed8d425812702c6fd1bb5380e1cf940c851f078435c828e9b8b1dac95e4db187363646b0d83bc99d31ba427082d0829f053c60f4cdf8e761c1a131cd9119d2098c66f4d919b22098cb454d919b1a0cc46944d8f859a0c8a689c39d2cd1138e27186ea999b138c090414f829e0abc0e04ccba466195a661d4230fa132c626d8500984b35549b98d42829f053c6ff4bbd86f20a4a0a7ccc7029e2ef4afe814f176d30461be83be98030e0c6d84bd98752586449541538d1e1bb43db414f829e2f646008d8f1849053e66187f7182100160a98005029d304666181c10106332c1c893e7182232246668cc9194a32c41c1954b052530460e08ccb07224f9c66180832d7230446898d912da637141c1954c9823070466596b907224f9c0418c1119d233dc6abc37d2bb53046b5c838318c60e0cb5c839127ce3042665ccc30106355c6448ccd19923294665837d23ba47041494d5781065ae46ab8d131c063644b698e0506fa51d26abcd571b1f5ae4b674d838676308c7004d57810633a46c68d8f07064774ad6892b126635e48ce88112a124efc8e18d831ade048c26c857f0a0213fc94c92a8998707040418fed2c76355c6448ccd192a32941be832d077a224c44a919d23ae46bca0995d31892330c65c857f1bba332cb59c71b23c537768e191bb02465aca6abcfed2c76070404196d51aae344c6c8837d065a0ee444a91d7277e37146ee8e050fea0df4b1d83b9112a475c8e191af23761bb4171879d0466425ab6acfed2c76362cb67c37d18c53fde15e832d1fed5a1e8eb8c48982335bc60893beab5b31248f693729bbb0df41c886ab208e37748ecc3bf23b231227f6ccc71fda0704ad696871b1549b6936828ead0f020c68696b906f20efc44a91d7277e31246eb934d23c636fa608cc11106956b60e096b91fda0e4404193e71d62362c6868379077e22548eb8db1989236c2a11c38b1276250c44ecc231139480e1c183be9fdb020c3fa92031c0a33346898d91070a3efc44a91d7235e308c8e191bb02460b8c0ae8feca4071fd4041815d2846332c6448ca507060e741df889523ae46bc6119202a847020c68696b92b5a37f4611893b284556b60ae87f51bfa362c1c18fbf112a475c8d79203a38646ec09182e31fdb425c118817e9d63160475844ab88aa12d42554c5998b237fa7a8c12b240531663618cc694ef00fc06845cf925620d41c191c306270b6c8dd41c1838231d2149c39d04e30cec1de41c1983e07040d34263865a0cd468741c194ee070415a82710106362cad687e71a1a02fc149968718b202fc149838705060f044498895243a475ca4981870a6e14cc29c8125025235441cb82bd04c606bc11f8f51256e036c087810b2cda10642e787372ac21ae47f6880100b601641894fed878e12ba7a8c2bd0782224c43d921d050604fc0af815b11b6) (ReplayFast.packedGroup 6 0x622ad9c3b12b650b0e09c82c28f870e443e141938742064aaa3c2512a8d138e16784e2adbb00bc85148c98b262322419c067106520ae2f0882aad9f0df4b6756db873a0e641cb8c9cadb33d6c2138f74adaf0e1c0c656d582ca4c42b69c35706495b3e99a818c8d6b04bc35a56318c1e58c2847c0e3211d579607195e4ad9b005c00680cead7f19242f956bd843e0844862560584a61a32affd5ff2c095ae61be9064ac0b3d6cb028f74ad5f155c2a48500ad330e3c3e445ab8b56250273dce7b0b615a5e2c69456ad170d841ab82f8acdb16341ce9064acd3412c1e05659873a3ee2099c4dd0265594626e8174ac8b10ac89055438302550a48fc56b123d58ee9ed8275091d4cc60669331091d58c602583fcac330df40c655ffabfe44b420f914cac0b10747b155ff884a10ac88d55fd86fe51728fed26523fa396235ac4e10d6957ce0b29594abb7414c1fb8fc90c320bf2aeac60d0c220be2ae9c60f07f957362b485651afd361e39d87491b0d572e8d29652ab9335dc0608b22ab7f0e748e155a5a0ba441c18890b2a6630144998559f871e52a43e454ff8b1a53faac1c583091555fe1be94bcaaf306cc0da8238aaef1e0c49248158b1e2052ab8c1cf00a555be1fd80130be54ec616283af064104ce16381328d6b0b1c9d842698baa1ad20cac58f04d20652aa6c39b077d552e65093bf15bd03de007800d01ed54fe17e82fb071a076aa9bc38d2af1544e26f87610a5533360ab8cccaa13475ca8f5095a28245742128f689b1f0ebc3f24b998c2a0fda5aecb99212a2d7419a8b528ec70ebc3b18d8eaa0f04d4029547580de010c05054518736469aa14d55b0fc9503602195d0a6bb1ea4162935ca817066c0bf5403a806502c109821f1e99502e7a382192111500e8528f75042243429f3c6190e554cc61c6804b009e55ea956c2c7025e0482039c15f0a5101c603880732b294a1e2b485671ae94a0e8f3959f06e9498e8e083c0a4bf17842ea872aa22b06cc0dc9114a3eb01c4034817ea3ab1bb48e1c37f2b4a1a6288ac5ef0bba55c2889d4ed06fe475284ac33f06662e32847c3a529292e665aa8b99066e2e1a843c62f2561417e17d86df208b5934ae64fed912216ca7cec37b06fe2b5a7b5c5890a1d3d462f685e30ee93d1696a93a680330064006813c8e1f1c3cb4b48ef873a23bca184e1f876a387a755c5812d7d32e60c08cb90345395e2c090710f890b9609582e518910a3e37e828e9c0b1cdc35c87dc823304641ba4ddb89c2376a6c6c60b23ed344630d872c99ff33fc7028d1099ff1be467f481b8062206a18dd01306363fba65cc11b06e9007e00f8eaa86370c2c7f0411b8636046a43fc39710fd32560388e5702e9219e0078866979f003c00680f8803f007c00c80f6867b4744abb8560801300240d3429986720cf46c640098012083465c8c95056e5b34004820d01062f3c1c882988f871a9c38c87c29e3711342684e9bab6e539a70fc1810f52479cb2c411b8236376e37382d097e70e845f94a2b8b2e039c5154dc3870615c4a0541e383c60cdcab794289b07160427e4d798c261cca543c157150d35be39193ce9aab05249434c959bfe020c64a8d0c9aa70e746ab4c95997232545038d5283e74ab40f94c95801232540418d8b1bfa354c1ce8379077e0ce42bb95ad112a375c8eb91af238653243da87b3029e048c05b868f0dda5a041f983f103ba425a6a9cd8b1b7e0e741bc95da9a87084c7b54d29874e55fa67fc6f719fd32e664a82b8994b0af41474c95841a0022174c37905d1309613e82b498030dfc3da4a7f8ea2137c2934a7d8c8a498a526c23d07022192515c6c309551ede1c287b694530eac0fa83a90b36545ca018322944b0df48e44a0787224f9a004c009183d275eae49566925b0e4438687c492274694b3b41c187220dd2004c1c1055e002460f48db816e048c34786ed112f4c843d8c557054d09e605882a6801300240d342439846210a0a7d11323850026b4c814f0012090c0e083910ff209e434e837704e6362cac183bf112a22648eb91af0f62209444b8dfd029e55841bb94c9238646ec09181250dda0b8c843909511b64adc7e8817b02063d1246dc1c107220ddc0cd904512260c4484795d5184a54c49f848978f2208e403f809f02f64adc06d966d022109e61ab83592c89090e0418d0d00120704139839106ee090c13c8d8b2b060efc44a91d7235e1ec49df94391b8509e61218009038209ec13c814f0b4e0d5c3f087e307220ddc0418d8b112e560c1df889523ae46bc62496af1bb60a9c22c94e68487070400483910485225e2d387e10e6e1f8c74d874f2b06539c2eb8459054e1cccad884d1091e0ff4007800d01f64adc09f887f1aaa56b46a1487f865a21fa153c57f09260a9c24848798c321cc23d8c32d184635523c4c6170d590a3e1c1828e801300240d343558c324cc2147cf511891079e8f186ab0faa1d9caab90708013020c686814f03ce07046c5828f0012544a189c0b108bd00260e0814f03ce362c147958307060efc44a91d71892375c6c583830382053c0f3828f2b064f9c1df889510ee475c44980830fce098c0c085a70f52160c8e891e30dda1aac1da91e706aa4adc06d87b106ea583411d826b20e23d3c43795830706331c6a88a7514f20a2c15e8ff703ca22241748539024a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8a717cf0d298e3bfa680d3db098e4f7a49bd1b71d1124660368043044e028248bc6192ded220e5a38693165121ce2fd841d2541214e314865a83b31844119827703b1213e3c7929a903318a449b4709873a15a4b7a434987320efc1a482908db70e6c2c790648c0f1ea443945d1875650a22e6c677008218e433945cb871e15f4a3245c99136171644891948a430cd4b3b447d871a4714b0686ce868708bc86c401f8f22007c8f58307845a436208bd02b22a903de42793d0803f1dec3c8878f1b4647ac00f820d083218e489b9187046e40ac7bd915500624c8c8418309200a00a6a7190aa803f47ac3c8801f005243641179255267d00a63c8801f00524cfc11b91ea80531e4478b87910f1e03dc8c3802908324c8c84191eb041a368c02086390ef642ac0d993db20a6139c18382e12082103c1e687510a42045c2f9430786120d0c44183070da6172a014cda30f2210649919083061247ac10680410ef60b7c303802907fa139c1a18307910a220c48a86d31a010c161b583650641045e22c84f4805300a480240f78f223c6200fc3cd0832010431c879127b2007c9e3811701ee0d9c1af87ab06e21eb47358ebb0be655bc79581b3036a11fc1408e991d6e0ab47948261051226da07bc117003e106499191eb041a368c3c786390f221dec07b8f2f1cfa495475a8305046e38ba182c30900564014a718e9681ef106400f80f7003e106431c8eca822f007c9ec8791022e49547c94117a7b21e446d18419003e4c8c7c48e4f0f1e3ed472891eb041a1dec18480f7005201448028f8e81ef029c020878f0c720ff41fd847d08e613d47c540a78a42509200fd1eb046e1e443c78da323d64f64106918729023ecc015801f2df2216a00fd4810f224f647d9877b0f1e01046d191eb041a08b486c805b014e007c1818759259607c40f5862f05061b448ac40a78056436402d918708320ff49ed90ab27a2401442a83090652022408180a705064fd48aa40a7a10640840cd80f6803f52043c893d91f661dec3c78da323d6083411690d9298611f48c3863909ce007c091802b00b606b420c94e321560b7c30393d1200a21344298305060e0c244438917068a172438487a106fe174436d83bf1126045c3fd80a71111007e273802b0f221e3c8c391eb041a368c3bd91b320820b8400f85c50b9a1c2448c829b2c01007e02d820d277a07bc141802b041a420c40c80890206007c81048198056083440c96f9a48a58069e882332155530e20c84cca9031e447bd401f8336007a928d25125954ebe18192caa67f3dec8aa842322cd40968129154a0870b7416f9042a3d7010431c94c2a0573dec20f9136a04b44dc20d9166934b116424849a39346269419689a09f1746cc2074dd5846634226d2c2752745342613a93ae925311144944d018e1217349de4c2b8c5a1ff260ed0a321f20f66171902a839300f40e441bd82460e741bf9602831f57148c840d7873a164ca4095fc808319a4307860b0c22199c3c787910e6e035cb85804105fa048c6d1818f181635941998d330ebe1d646d28c2b1b55063e3c8860f226e063c6d180410f221e3c30886690c7206f416282f906be0d74b45933e837b42acb7d820f261e43620c7c18f07b2368c3c786110f22199c33481bd1ef6107c60e8bf522aa4c8c90790830612436260ec77b0606461c80290aa837b1e3c30896010081063e3c8878f0cce1844305860f0cd2035cb8580411b4606f41bf82fd02461cdc63d8c1b0aee0ccc6a2875f0eb20b146ea8de32c16164c6358c1d2302515c130893b23ae063a0decc7b1af501063c8878f0cce1844305860f0cd2035cb8581bd19d62fac0208da30a06048c39b833319c21d7c3ac8d091a3230ae2c9945712762f468eb8fda808319a40de8beb0f22199c308860f17a24424680913721565be4276820f1ef6410486c804126d92f463c8878f230d16ae2c685ab28ad06f63c8878f0c22183c0de8bd10a0605f4b7d4bd197a21e4460e82df2211307630890aa97a319a4601860f0f22199c308860b01ae5c2c39b8da3065a2fd43af8759183a30ac2c991bb23d6515a0dec7910f1e199c308860b0c1e19a406b970b037a2f4460d4da38f2244220dec7910f1e199c308860b0c1e19a406b970b037a35ec5e8c703230d06f63c883392211035ea788eab0f864e5406b8d7119d6316c6b28c031af60f5c0de909881af2f446058cf31b4631846cf8339025606f4063902501ae3e2a5e8d70d17d6306c5e88c130256031c1eb902f01ae3e7ab86d109067244dc68083d719f15c2e3c886691b2a30a488483390666345c6ad82c52c160ae2b84c57909f95c1e2689166ae0b155c2a484fcae071674a1657018a9e170a261c4c3164e12f459444c3898613046cf54e1ad9a538273dc58d1cf55bfe2bf84fcadfb428c8b882df21f95bee88490ab04363deab7cd0ab04364422961c57b2586170ab7bc579236555ee1c681cb2af54c9ea5a86ad0f5a4c9a96acfdb25aa065ab7ac37f2a1a53fc47188ed235e204c34c877f07795bce16293ce9247248c34c56f18e3a5a62768c7e71d5653f434f8ed0addf0ecc3ef56ed8c76103ab75c5b320960a4a1ddc39d077523be1bc833b11dd5ba634f93ccadcf1a9439287c8adcb0ea4a18427186f209c2b71c5890b5d5b861c1818aadbf204c1e041898aea) (ReplayFast.packedGroup 6 0xb49f18341115630241ed83dd02fa251471d8e4b1c8e383c3c1805d10e623fc92b93ea928b00b49f181011d923c7479395771c5122ae2b68401088d1e7e2b68bfb005a1e7c60648539d9e00b44d487ad0f560d9c1b681b30c2217cc31e863906463acc796830b17e11e7e016856d17f61e9c60b856f0f5230644d48341180e10043d687ab0aa60d9c1b685590366111c30885f30c7a198431c8323182a149c5f886f7181e0e8c464464f8c363c0a2b6c3410c9e39144a28edd1d863c542b68221042e388c754864726c64d2c78884a31cc915b676185f90c4e1e7c9ba88fb11f223fc90888ab0652214c2b68e7102fa388a4d5c9ab2a52306a469c27501a915b6313803125ba338ca6583e109ae164422a856d11a52fd6016855d0aa6152c2ac8ed317e939163278f151e26186c781878d1e312fd678693a11f25193e76e89450c9e3c442fd83410f5a1ea47618bf52d223aa25fac06712392eee756873706ce0db47638323042a0c2c5fa4a8b8f5a1ea4b4848f18ef61df47818f128c9f3b4c4a28e971dba17ec31887370c9e0f1c1a08f0d0cfa50bc47c88f11e261e6436c8a8b0ff923c61a089451d2e3c34a1788fb24223b742fd88f10baa00b43d5835f0f4e0db49f18e712c5e00ec39983e108da391413a93ee928b193c78448f18c621cdc3278401078e0d042a985591e123b7429385fb128a185c30d8f0d1e2619f436c877d0caa23ec4788799151525162fd83410f5a1eac3d481b30be63e2433e8945153629b439c87431775193e7948611005a3b4c32792610ce24c0c31c8f111e063c348ca902b1e29465630085ff1dc940ae33e8621078e3aa478981ad0db223c442d8ec31f6b08549704f03805a1eac3d393e32c5e1caa327c64f1da63c0c308802d0f5a1eac0d986610be600540ed82750aba154c2a5855914a63c3476e8f9388da390a7c7c6c31b553ca671184451e07193c2664bf98cc217ca327c02d0aba152c7698d0909250d061a0864f08322fe49ed8eb697f700b42ae854b091a04042454bf997f62fe4016804d02725aaa77bcef71ddd2fee5fc8419005a2fec33b4ef79c46108c77f4bfb8682193c0168bfb10723ada5fdc54b0ab2542a5fccbf90682193c75d8ef097f30d043278e23084a3bba1a0c64f005a010c1a096ab10722fe474c8ef097f3193c01683411072010cb558bf9083a3c225fcce991dbd2d4e32890528683193c1a08b531e063bc25a9cef700d6193c73a806d1d4601a472f802d0aa60d9c1b68ec30346085c1848321110f2afc0728b5286833bdc169836700d2154c03581a300da00b43d387a906da3ca476183211d5239e41848217260a49445fc8bfb16a621743c083a9110e546c1a0894306fe5512794cf091e073bdc0368069083200b41b883670c2223dc15682b69def00b4021841901413b2e0d6926e9c5f3bbc78484211c5d3a9676e8eef08363bfa327c419005a193ca3a8e228ca300b42ae854b1d063694248464f9c6e3b2c20c842d0c9e3a94328822104323bdc91c8e9e9def06cc30e8cdb1d393a9676e8e970aa60f3c0d9854b0f5a15741b9861d1c3729f478a4bf78f023ae2328cedd1cfa19047888e7d0c4200b43288657102f3a0c7864651a0a6118401693a304ae23ec48292ff005a19447418f008ca3386c786464f9d960f3c20084190f5a15741b985530a9606cc2fa86510bee193c66d8a7d1d4a3b74016836706da20e49ed88170e460c8c7618f1506162fda765ce3708561064711802d28e93abeb5885d29c6f3c24690c1b30c2207b2016c2250059338e02c8eca99b71eb43d583cf2d7d249e48295290d2924963d587a90c8e1dba429c41d24e5205e2fb85f91e4e3c0c70d8ef6805b00b41198f088cbb336c6908ce30662359a27dc5c11dfd07b63d687ab079e5b0a016c02d1e5101260248275251900b60168edd041a13ec21585fb03da0ca447f88531d5107b610681ed1d5113ee0168ec30f561e9c3bd87831e26186c3958d1105ea58ba0f6c05b1d9502363d6855d06e6154c2a58ee71daa0f3c53e402d9d8607b4794802d011a09a63c18f12811b3b0c0f68f29005a083404682690bee17e47698f2684d300ac492402d805a13ec493408d811a39f43d385f70bf2392c7938275091209a2046c20d03da3ca4754842500ba39f4310885311f21b4c0f78283056a09d4722402d9d52109402e8e7d0c4208343d4865d0ef61e047388f15005a023440b86d311564b2c202830325f91976212805d041a19740168e708cbb023419488ff0cb9249e21284011cfa188430e80510c9a08c410687ab0f4e0ffc9ed872b0e66113c3bd81cb05ea120423f89011c6e249c14182b49c6f3abc716c5f712492406015802d1c6d07b673e86210c3a0f341188ec3041a1eb42ae83730aa60d9c2a587a906da06cc4808e191c3a29f432083231c5a38ac3c0830b1da63574714865711f21b4c36181ec92033e241068ec31dde39f42a9861d03660f342a587ad0aba0dcc53e85f70c423c54754878112024b827c5c46d07c13e267698f0c9d4b3a9474f8ea31c363aba769c7ad0f4e3b4a798c7ad1e5f1ea47874f298462388a769c2772cc13b2e21593388caf17dc32b4ebb9e1210947114eb79c463bbc20f8edc9d6b3b4c3c08f309d333bbc20e8edc9d2f1e047614e7d8f5a1eac0d983cd0c3a17ca735c6270c52)) (q (ReplayFast.packedGroup 6 0xf41f140378c8a23aa016c02d006e3bfa016c02d0117170478c402d811600b40018839011e1c8c3bb8f18811f00b4001883901163b0c9f187ab06be1e9c1b693db27be4114220843f0866120423f877b1c463c247778f0d12020884716408b8006022c9ed843f1e12000c04593db0882388c001808b1a024f6c21f802d1d86088413487a70f520134613408b805a000c41c835f06da4f3a02ece971e2901261c58e10806f00b40018817009212c40018e7d16a600dc2218d210c6e387424b8e2a806f000c258865127be00b441c835f0aa6152c3d387a906da00dc2e18d6f0fe100de0168003107212c432893df0f4e1ea401b8723009b1fd43ce4037800612c4328804d1cfa1e9c3d487ef006e18fc02e8dfb168a13046e3405d9d6a3c8a026c00309622d4c02484371c45012600184b1005a2d4c0248e7d0c3a0f342a9854b0f4e1ea40d9804d1a4218dc33080370fe2170a026c07f0f5a15741b985530a96113c66d8a7d17763c82024c07f096200b400188390c3a0f343d6855d06e6154c2a587a70f5206cc326804d089e012453e85c30ca24f7c20887f0809b2d4c0014049800600b46d2855300060f340d9861d0a961eb42ae837300fe12c4326844f14fa1a3c01688390f4e1ea424893df08221fbc7188c1308d6394201bc7a90f4e1fbc79584971df5000e46980371a42000c03f86cd0962114491c4037806e234c69080030d9a0d040268edf1d5a00c4300846700b60f84454881d0092022c10a8ec68093234c69080030d9a12c45fd81070212399c0248e46809b00dc00186cd09622fec1a0802d0f5a1ea42fb804d1d3e0864047881911f20a0c369805d08d638f49d080490baa397443e86d51dc501764698d21000601fc36684b117f60d0401683c4809b1b341ef80378c9e3c32001c003009a348470e93f904ae3b5430886cd09622fec1a0802d036601749d08ef31c7e180423383dd114a241c3d687ab25fe3bd431b8a530be5000e36684b1009a00b40018e1d1de2010c0648e3f29e601343278ef3008601a401b8e5e8193010c36684b117f600b413a80d329e500de366804d1daa119c01687a9006e493408280a5114a207c064849b04ae598c77a400380061bbc1ed864f0f5a3cbc792464f8d9a12c45fd805c87b71b342588bfb07b6017477043db8c461b341a085fb0c9e195447d9211249a00b42ae85530a9615641ed464f8ef6193c1e787ad0aba0dcc2a9854b03663c3478986170efa386a377c0030d9a12c45fd805d1e39000e0018e231e123b74037802d0dde47e478846ef8d9a0f7e2338ea90d9a12c45fd802d1d86085c60943c588a2301a001c0031c4502360bd812080073b74046861b1e1215642a584fd0d9a119c1e286230bee19f42588bfb06821e9c789800307be29146db88a124221ff447d86ef26f9000e23383c50c4617dc33e83411d861e0ca1788fb2422249c0019360811b3c24021802d03b609d4021802d03b6095c2fb86cd009a0d040d9879f011a38f45fb846b285e23f497f479f808600b40ed82570aa60f3c0d9854b0f5a15741b98a7d0c4617dc366834108ce4bfc4848905114e23ec926937d11e23932366c8d31c6e013445586cd1daa3cc477146cd91563bfc366879f11a70134777479f8f5a1ea43cf8f0f1c551b36455804d11a63bd40188f890bee01341a087ad0f522a2c7518e6b00b63af448e8ef90c7e4f2436648198432016c40c48d391563cc478848ab9dfe234c45586231f12388c4a29211134e3e242fb804d068206cc76182210cb223e436989a91dca186c66d808d1f6a3a7a4d4c34100623964789861b17e9269e77f8f890c4622ac71189450cfa00b476185f70f4e088461486ed0ab2152c27e89af1355251631185f7068223ec32c82211d85234e4558f89009a3b5470e80310c4617dc1a08ebd0442499447d921107ba396471f846111a522ae0268eef0f3f00b43c4c43b28e90136026879e8adb1eb431b87a90d9501363d687a910a65334429804d0f12119c234856d17f600b43d4805d1c9247bc9d047898ada2fec20083410f11214e24b8f108f13111c6cf404d8ada2fec3d687a7009a3b7c30887890ada3b644a2804d1dbe18442b68ed917f61eb43d581b30c6e17cc4298e3d08d6294a429c02d009a342476f404d8ada3b64026802d092e12647718e5d237a3a7c10b8eb88f131ab4770404d8ada01345fd87ad0f4e214c3c48ee090a70d040168c0b115601342b68341005a1eb43d581b30c22269c4298ee70c7226c42f949a79db21eb43d589a70be618dc4a248538c2200b43d687ab036621cc016856d009a184476c8bfb0802214c23593a11c79251624b8ee290e726c45fc8c2690a71cdc2a987a90ab2149c4a2404d8ada2fec016804d0f3e119c609404d8ada2fec3d687a7009a1e24780404d8ada2fec026861b0f5a1e9c3568f0c87b73c340808e42809b0134091962f0ada10041a0802d07b619342238c0909da3c4a1edc04d024658bc2b68bfb08020d04016885310e613b4604844700ba0f6a429c02d08d2303427688531e3d251660c8739181d0136016854b0ab239c49f184fd009921ce0168f270202392a026c04d0f3f15b477f43dd806e3e2a02ec7ad0f4e1e22026ce710f3e119c234804d00b90f6e308802d27423922026c04d005a18449d0802d28e6392202ec46908ce) (q (ReplayFast.packedGroup 6 0x233e1e783d30ef913c662488cf09e1253611e80f128d9252619d83c0928b4704a5e49278e3a0e3c17d491d858a0ebcb2149098fee0022482c2bd06621d045f948fd8a1a41fa439c3cd07a6218e2c084fe9033072c17e46cd873a53fa2f8c4ab243a20d22f6c5ad097625c2231c8e3235e4dca1e8c4c10b61088eb3b83bd073a285a104c7232a71077639b9696834320fca7d4015846a0772001c9710342206440e84450006068440e84c70b82007400a820923f639a2104c7a70d9900563d3801524fe1b320d0c3d1000615f41e681a1091a008c00a84630d56033a0d0c5e3000620642ed83cf079a06843f6866f0ce208dc22441a1893e29040018833103215f42e1859d0bd2176c47e86b107221f149b58015079e0f34224807f034219342f1817b013e19c43bd85cb2776197c2f68209064e07841118a33067227c2111c5a10446218c8d18a9b12e25ab44cb42099032000c2be85c3034216744198209120a29b2104c5e3003a08242f486cb1212083c2f884a3092e3f822f8d0c909323f9a2f6c5f10bd2176c2f688729213178c00e82090bb619c43bd85f10bd217b4484820f10e524261e790c0920b0f3c480d10721d6143482e48fd879e0f3422480030afa484c1c888f7813e0ae2419c57d0b3e1fa42e14003893e000c54a4819879a0f3c40e84470b7a170422684c7093e17a42ed802314ee20cc3d386cd03020d74a2992130d6209fc72a8257013e25244c094d703020f3406088191cb639fc7294833879a0f3c40e8447098e11340118a770116295c4bc80c10b82393c72886cc903b127c520481981ca263227dc59d0a51127e24f83cd10322074419823709f521f62ce85c29067206424f823710fa0f341e794d9083220ca478c78d01b1068600e8023034122ae2868f8690fb0f3c1e68e991e1120761e7849f1032207411590be903b0f3c87583cf103a427440c887d093d22a631793bc90fb08dc8a6817b02fa41a48189305236e494a419c6cd09a1207640c8231093d206600a801d0832028424f44fb89f61e7e890841d22b913ee210841b2259127e20c849f09f51bbe4fd812b2dc11b5638d83cd07a6360a24fc49f09a113ae2d184ea893f0f341e78eb7093e13ec366c3d107a61b3227dc3cf079a13ec7ad8f6308363da227dc3cf079a13ec1e783cd2242107c8a0449f879e0f34a688e2088c715eca55408b893e13dc1e783cd01161b542318ea681170f3c1e6808b1d491b561e783d1079a0f4c40c90250d9b16f42dc85608b6f46dc9e8457388563d8227dc4290846446a276c6ef1fb513a60d781b110c913264b994a1138d127e24f800310f9049e274888a8007132400185bd0b7e459a001c015004629042b980d1024e13243cf84ed0daa210c2db800312be01ec27d91d10d9a168452d96ad131913ee77e84638b823c5a03dc4fb1e31000ead68127148215dc3d083cd018211b4063846312a639044a6892b12660e344088fdb024613a4445849d0b0e252403d91d106da000c17b479f8c62298236ac5ed0f5e18c42ed872b002a008c520857301a213242db86d50dee295406089728dab461c2e091628b6f0f441e98e431f4616dc7d946318daa13de24f887c89d70f3c1e994dc893f13242bb83c309d6127c09383cd11c6475c8d784ed1fb653248dd8e41024602dc376868f2d022982275c12709d6238c8eb91af299211b472044eb899215dc1e1449f899216cc09383cd11c613b44554127899213dc2bb83cd024e1e7c47183c310f9049e0938a60893b0f3c1e6866d013e1132093c8a9099213dc2bb87a12b5a20742c585b111c2238c8eb91af1fb646ec275812711161dec1e69137079e0f3488d85e90bc6008c24e849f22623fec36586cf25f21f541559063226a42ec318883291571e7c52348a99156132427b887d0aee53248eb88a89157132427b887d071615dc1e688ab12e6162c2d888e323ae46bc7ed91bb283a048c376850312c922ae05b84c909ee21f447880c1115523c626485770d1e39044998891078522ae26484f710fa22ac478857f152215dc1e1838b11c646bca0e8a6091e3132427b887d11561ebc1e685850b661e7c47148ab87a20f342498a551156048ca2a8fdb148e20fc49a91bb0dda575a455c8ab11a73fb449948ab87160f341e991bb283a1bb42828a469153238c1e144f7915217042de84f691530f348958ed91dae20622b9c4c70ae522862c585ae903f0e741de4651813e19c22b9c57b0ca113262588573103e19442bd881d2b5a132452e481f903e294a43ec5e90bc6176c2f69592903f12d44b8481d92d2020c4f548198b7616fc8e8457389620f342c5881711c6475c8d785732992390405b868f091e294a40bc5770b5d15ce1c591d7235e15cca6447ef8966294a3cfd1d7235e554c7ed477d8b4a01ca377d1ed1c8113b68eb91af1fb613b48dd46d5879a0f4c2bc86d528b213fa36ac3cd07a65c22366c7a90b3e4742328c3d1079a52ac246868f0c9f02dcac744f7879a3ba477585b923a113261e883cd07a615fc27e963f091a1bb43479588887f13b41f24433888a19da1f1c5d50bbe1ac2044c1030111016602c802f29890f7e39496f287bb1e3430987b925350f6e27f94370a010f163c18bec86831e0c80242218886183c47b40d38b3e1342064c47f0c260fdc27b84f30f724c9c2db84c8811f) (ReplayFast.packedGroup 6 0x388a047c0c900f605e476e9239005a3a34761821d0bfa1eac3d38eef00ba4eac95082d3132e23ec9089245011e4f4c74484e70e66184c20a8f0c80bb1eac2a987a90ab21dec497805c882b1a4c6d44269a47201ea064c07b02f210540bc807b1d8603243768269005a3a3410e92390c9a3bbc3138ebb1c5e152c92288fb0cad152e777864d1d7600b4746855d0aa6152c2ac81c52d06390a064cec31e26032420ad2391d310326001802d1d1a08742fe81b50f5a1eac30c93590be639c4310864724a60174665407b82f2193478c802d082a01ec11c897d103a3aa476186ef1c4600b41b8855d06e60d7c2a9854b06da15642158e8d1e263b7430c93590192243417b8e711e1a0a0472182dd04c22f2a377c02d0c9a08e4711802d06da0d7c37682f9082a10947468eef005e265c9e886ef109a4c8c36993051cf125f60bc864d005a01ec11c8415181509a61348ec2882b00b44be84151d0925f6016821d042e3a024b8c32d2ced17e631492b080f705e478c807b02f617e2429c78d0d6e4a6427f45f9948a10543d687a70f523b0c7548e79260a216c908924524a639c49ac8edd007a3a2412b966b1e1a4d844be407b948a05ec0bc8f190bf201ea32dc2af014117e6326806f0f4e1ea43f893470f3101ee1b3836d064205e420a85f90c9a3c643d585530a961e9c3d485590a521fc43fa877b0f321de42ea863f00f6260474c407b9cd6196c47c86d31d5225c4429807a92e33af49828e74882b08741098e9c82f33c647848415046e19dc3c9817902fa25c24cbcec305be3c4a4c0c045259a0ff247ad5d10cbd05e67848f19082a08dc33b87910f2605e41b6802d06be0be452286ef86da0d9c1918ec31d521bbc78a4179805a0db41af82f9046e0dc42ae83670a961e9c31e9683261e3a843398281064a183c0bc849312e23c34467cd17187a1a4c67c4415882a388a377c20f298110560168e8d082a1bbc016836d06be0be47618f1305be33ca377cf091e321e9c3d487930fe1105678c87a70f52233c7848f190f4e1ea43f8863b27ae1bbc11687ad0f561e443348e87082a14247618f131e2a23d475446ef8cee1e4c4c084b1148a1bbc77b842925d63b72377c02d06da0d7c17c8ec31e26086c37748cf919e3bda4c0c7a70f5225f64678efe92e300b44b88e851d2a0b8473649719ce60b7c1718e6e92a7182c35748e58c7a08bc98748cf8b821fd2450d19d2c9121ce0168219043e3a022fcc02d0bfa17e474a481d9c4610b477f478b9f1e32b2377c2df17cd1b563d587a92a59178e5f18be5066a2fb21e1c4bb0785176e1cd837d0ad613deae2818c88db3efc8d28d2888d70da41ad82f688d30104339401d803a11a47d184671f3d11a6235846d224100768af8fad08d244ba001c01d132e000c53d858f146613ae1cd83cf8ad60f3a264d649233e47fa24fc3792dd50a4e19f83c080471284445401d948200742d48a7d0526008c24f80230f4e060400e858123a2161c51983cd86fa15ac045c39d2485008e1498a33011600742d48a7d079a2a9c4d38a8b0412008c4fb833913650a4e519808b06fa15ac00e85a914fa228447088ed233a204c2648aa714265a5c14983ad02ba1cdc9e589f6899328cc2b5801d1142238c8eb9191024621ca24fc6d5154512761be856b07a712ec83240238daa127424f401d9466069453d856b003a233c52d8023073a0f3e2d788ed10263042111d50d11da204c1ce8c10804729ec2b58a7301162a9c0118a9111c623b48eb88130445008e53d802300e74834a81402392fa29ec519837d031a528c4b8401d879e0f4c2d38073034a29ec27584f72ac23d440ae92b701b21fe400e802313e203ec2ed858b0991176e1e783cd088e2072264c1a514f615ac27588a111ca203447191d709ee55847a8873701b21fe44a985831466178c2ed864d0ce2597415784c913020cec3c542238ad628cc377837d23220e3c38e812305f60bf41628a1704460e5c19989b50396594c4e64a438e72515a36dc5690db525c64b88a43139a2a563fb8a06952315ac4504a8b8ad65434825881e94fb29ec27b80d912a613ac2c087f894db167c3ee481f86fa207a40dc21b103529a61d787e294c316341e84a13954e503c5094a5d9496084410f90dc94b716342c48a7294af15ac2d84a55883e452a529cf730422433a523c3a70d86039ca104a45805a3a32521ca5b018225f2520c00314f528361d18fb88ddf1bbc53449fba33257f2328d48f227117a61c7946289ef17a42f186cb0006194427b8a948ca3000c32889f1834e133c2c1895292e3022c5534651800629ecae384eb103a0f3c1e686509227476c0cc46518892178c2ed83cf079a194422347ef8736304236dc37f248517b6196837912264e9a2d6c56b0db513ae275808b14da2a542c4856b14660df42f689530b06294c3f785ad11c6475c9df89708bdb13ac536856b0b12265c2f68a3301162a5436a8a6109d629b447088e32346475c9d3918f1892283409f891d13e127ae26791668db70df436d49e3884a3d62318c39720d5127e24f8630938f412c1de49bb87320efa4d8c391242526ae19a83c0935312cc2d849538302254a4d3c08b153d26361da948a9303278ca8f89ba92f3039c48f4973a3ae528a318c631148525a62bf850492cb00b49d4495f875a54ca4a9c7a92c55)))) (q (q (ReplayFast.packedGroup 6 0xbe24f2c9e5153a27d437e8a6493cb27fc4f286f713e5228e21388a293ff1be43818a6292af27b454686f915251f762f585e50fc2255c3ee49d3865a0f02009c9ff0026274c51c8975034a266c1cd961b2405287e0d2899293a727fc0d28993145e0e6c1c28a1f0fd60efc44991a313a64f04072896c943f0e6c1c281b3077e2254500d1af23ae0e1450049d1872e0e644e84a19870a57f444a91d7235e28066119438933b06944ce49ff802625444fa81a513be587c4c249e18fd626324c8c39b073a26724c7c0c108e12626336879892af0ecc36741c3898e170a009c1a5132625b40d289e10386004c068c39b06f23642009c1a50fda255c009801b004203e40728989140e034450c80c11f0926264ab80130042033c4df80bf1f09258e854909c838727843f6857d036a070c4b183571d621f144c786ed13120cb44c38507132225fe26b84f092c7258c4c4832d0672261c4bf81b9036a0c8c190817b036a06cc11c8a010f1e50f24b1c7ed1522261c1968988838727844b187ed1522070a4b1c96313c21fb43d38013004a06cc0108a1f140250f450383910e3603448f3813d145e0cb41cd8ccb14ce03040da81b913fe29641908ca5827e5a22533ce3505ba38e251eca3d065a28524fec32f067227f2500c01b004203e45004a1f836a004c0dc895712f60cb41cd859b12aa0c8409f8177032e32946654a018bd617940da81b729de0ad24b1c9e10fda0d5c758839512c6255c9a78a1e92c727841bc87ed06ae3ac41ca8ccb2b8a258a4e9d56712f5258e5008a910756312453389631a52274a665c8432346475c4499203143d280650f832d1892280250fcc49143d141e0b285068387070c1968a2e93c31fb466589e5034a277c4c2895107364d3c4a895112c4e2782665c7ed036a004c0dc8eb1194a0d5c1bb8391024626e40d28177130a25445a98321017e279c4ee8f45030d32b638d91b293c326e450389e0994b1fb42be8eab0e36140c3ce85011cc65c02136c5a304d9273e4c280e3139d30ae3fb921298331e443384c17a8a20f02607c357064102064978080981b0cb46524c0b8e524eca593c4b7164d30260fa90589107220c5694c07822220944738a5697f7005c00680d097f308248298c7a83ff0b140ff4bf782725bda5fac7a10ade21a23edc39b27da57922f8c5f1277d14ce2c884b9080612b20e1cd2b06fa070c6a687eb0b3e2e2c2ca839b161a559c4218847108a14cc8eb880f11aa3514b1385791a76170c25884c71a660394afa84030a6e14fc256818b0d72048c3ee87370a324fec09f92468a67070c6a684d7161a16543f5859f1086211c42291d7101e2354b138d3b0af6170c25884c701ca34cc201850f1c0a12b20e1c59f0eae1faca7e948b07660e541b2835717762c343cb879b0c6e1b3c2998579038514ce6a285710c6e18346958b8b06fa325c96c86cf23fe275c29985e70d0e210c69d91d70af61f1c0c6818b0b861ccc05b8123098e1f6c5414bf387360df48cd425184a25ba25f8c455096a209445d880f021a11bc253807f07aa53925f6c60d24352106b568841078505a627081690a5521d63b387610ab921c6a189199103d14ce6958c4b047a2e2c071839906f602fc29981a723fe520c42188471aba475c4129535021e356c25888328a6721c443a91d710920634299819897cf163caf24be586fe569a5f1c68f2d092e8e1be8ba3103d2f468eb91af1bb92f2e0918bd09777168c3ee4b538afa16742e18eab0e365bdca0f942d009e389253ed1d7235e3f6c8e787b292cf1fa41c787c49237167c2be87e115361f8a278c571025613c23edd3db09251b9e31c86e70ab91ab69e886d9109a246c3a5456d8012259a137c2210c6e08dc30589290ada08dc31b8681270a533c31b86810d9618dc30589290d021ab4110895304fa497413d826f0fb608dc53e87a90fb20dd48f382b70aba0a9416786e916a6152405a8aa696a71ea42b0845b154f026c04a80268adb1a0431b86cb25b20ecc2b693850c162d4c553854d0f1e1c343f089970aaa479a2a6c7c50a8a15343f091e712192d4e35686af04f609f492e91e7121a1f842a29692954f09ec15c4aa3ab0a524a54fc391125a1f0c90986a10ab92a6e31f92130d0217ca548c7592a2929f631b926a94f701d48e34a738d0219042ae408980ae00ac0444a5b86fe5532522c5650b5d04b67ed812d299129062ce93508eeb1dd49ae876e94671a0c056845e8007000c76845d18006174250bc0032a6d284e001959e93ef000caf349f180063a6a4e6c003250526d60018e568e1f000c38741e78006079a0b3c00302cd26ce001960685ab000c16a49a7800654ba4cbc0032ab92606001969a92fb000cadb46078006181a49cc003244d24460018910925f000caad490d80064bc247dc0032a4120ae001882a82df000c0b7481d800648c23c4c00329511bbe00194348d27000c49c464d800649e22fec00320e117ce0018fd28abb000c2f940278006009a2a5c3c7185512665fe85df08bd10562d187570fb909a6134901b0932453a134c49709364002115c06f269105e62fe924f24a5032611294ba811f08c43c440158086005203dc04507f1017604780c900f605e4016835f06da3a3476185fd043a09a4777805d254223ec92292531ce24d6417c8f13132e4f445f3802f0456) (ReplayFast.packedGroup 6 0xf7e1c783de886708dc2194a058b065b9a0e4c6090391213e306884e92730d8c49c4a038fd62a4223dc47b14650056308801493fb1a8caab49f588764d0a4f9c02d1c2927a60168e9093cf0604b0843538f4e29220f1c39f03c50d361a6835293bf191cac549dd8b2257e20f3c1e7140d27561cb8ff6829f0e0c0a749a78756269a4e5c2772c7521fe1bc887e93931644afa4285873e0a1249cc371127120ae2f7882a938f168c101825110e927162d188750fc1270e16686ea937f1f9c75849bd938e16ba48dc7e9123507063d381c093730304ac7497387660dd24a3c39d009116b615e8d54836f0cb415e82e880430df41cd858f0b5a0efc08291a68037251c3d3801b0722008499591e680430e5400d8391036e06cc01082810d5628bc6ab8a4e92af0df40c7402193860ec44b98395075a255c25d801b0722251c05b96950b061aac01082b72af201fc089882511ce16ca4abc947140a25cc544808313d2289c1bc832d0772224c8ce895692e7006c1c88ce31385255eb2489d480431f1c3e487930fed006e4ab89470ada12ec4e4949f1386255c1be856b00360084b3689cb19c60364a7e838f0e6e26e44b992b7054a03ea4b9c13f02ba21fc4de49579392270c4a3932b0f4e27744ef91e706ee0e3c4df87e712ae0efc44a91d71389255e0da81b9072e53d44ab8973137926fe4e18983137e0e744f2c39714292716a5189c4937f26fc4ee49df93ba270c1ca83b5137d27764a385e50bde17742f5959293b70a9c09196ae939f0e7424e49c9928e273a4dfc9c90b1a12744df49cf944e26fea4f89be9393527c4e549c3928e069a4dbc8e7078526861c193be933f27f44ef833313b926760da81b929ea069a4a3c947145d255e4ab8a0f065a27ca4cdc39d0732276a4c9c59f0fc5251e0d2894706fa0efc44991a3132526661cd8d569327559c4c945d38e021bd42e943bd87160ccc1de499186fe46bc8eb814f036642422e4c58b0b91261e2e483be930706d40dc94f48fbb1bb46844747a8f6170a012c28f23ae0d349ee4013802600943a38987153a260c3ee498780261d1c01281b9034a26643ee899119ea261a4ccc37d13ea266c4ba833b1b61255e19d833513b91f762bb85dd0bde1cb41be83bf238622544f291d71a411d1e0da80250026298c1ab95f3034a261c0d98a93094315dc1be83bf0942470a009c1a5036a00940098507036631ec4c387dd12ae0e343a347dd8fd61f723a3c74714ca27244ba89858ae220f23eec59d0eae1f724abc98706fa06e40d982f71472048c552899b14ca28442b88ba32a1e062a3a3c1b3037a2a5a0d4c7eb291500960128a930e8e06a24a8c37d27d91d1e3a389510aee2714551896c8e8f254454687470736287a3a3c37d2226590452f86ed12ae04e43a34983873606944cc4951951a0cd419f833b133a419c4ce81b512a226dc4e189b9137a0e647df93b1034a224c09f8983234654f24a8c37d13f2279c4a881a5139e46ac4c2499d933a267c15789a113f30e3451c499f836a270c4dc89bd133e4ec4b2e813f13060e6c2ca89adabda1fba4cec577135a27b4504896d2cba20f44a3c39b132521c6ab082a5256d1d1e0dc81b3263900960d487eb0b3e2a4c0d28013004a006ca378175130e0df43a3817f0246580a3a3c577036605f48ea82fc89431bb444a8bcb05f906a654b81a90942004c0d981bd8e8e1bb40de82fc906f2254afe47478aee56fa250c1b3002631ec1be81b5037229c45528a650b260e742b884d7034a266c3a3883709420d5c1c68321139204fc0cb884323ae524c4ba44a1873a1e8c009837d037206cc17b8123031620d48d1919d1116066425087d2906f2a94538951914211d1e2c981b5037206cc39b874914220c9c191813f06ae065c17b8843024620da12ccaa5142a272c4bd83972cfa54d2121c893112a22248eb82592dad06a62f285ef0ede280c4ce839d10e229bc2c982430b262a742bb8947073a0df40d481a5133252f4af780492c822e8cb678893027e051c2ff91a3233a367c0cc951b28ee27cc05287470e8619f47574243953a06d40dc8327064604fc1ab83ad14c626644f98243032d21c64ce839d0bde17943b781b5037221c419d8327064604fc1ab83ad14c626144f39431233e5a22438c99d073a27e44388a7093f326741ce837d036615dc4fc964117461bb437c812305fa279a4fcc39d10e126762f785e50ede2a94550899d154206d40dc81b306760c8c52c89f8933b15dc0db81b31c0a272c4ce91d7235e532472088d9016e1a3c6ee89f8933b0df444a94bd133938162bb8aa312f5280e1be81b90366280c5528a151542383c1cb89ab2c82225437686f923ae27e47ed812305fe0e344e5953512f5280e1ce8e11103e224c8ce8e05286250445014e119c222a745378a0f1c331d2406b4e11866a2844501873901ad383e50a8335154138165379413141d37761c682809b6f084c70c4da9865a0dfcaaa87b2924715bc37b89229b3f06d40dc81b32b2a29661ab8a58928b0dfc19d894511b1360e90596e29a6715a434c4ce38302338a694c1492c49261e1cd8397130d34867ed8d0982465bda679d02320fe0b8c8244ce38f520ed48f34973878225cc44a4cdb913622441e14ccb9126594a533c707103d298e0dc81b314b30bdc09c9114947306e40d989ffab36)) (q (ReplayFast.packedGroup 6 0x144409f92b70a1e036c39b9563095d36c61be95f09b3f137cad74d838d06484a147c2bd06620a3a6aac6a70f9109b60af826c9a534a442484d218ff200220d1c099150e024c013416f8b4a05bc0d141b7a3a606da4b6c96d11252eee43a801317760ecc1594cf58faa26ca53cc4a514f1330e1da92489463162c253496d92da07d415c49c18ad2360c46c49958dda478a4c5c7f5001125be221914c894b1294518495b88b21572252c4a512de256c252896f034a28944c547dda35e475c7ed87dd237525be0d28995138225ba5ccc6b90e6e29b254dc59d25792a4e40e802707e613fa547c72923c5294602591b8938312e44e04a3f8fda281a510c3fb141d27061cd89c09437191418049c181ca2702505c7370a1d0fde1fb8b990c321f024f7c36506ba246a4ecc3b3123526be8ee833b24c525de1f794ac92bb05c43b5963c89e31bf4278494f858a34e24a5c2c519e912960d284a5132923061f38a930dda5644b82868f0c9e48822a1c3352225129625289590a8612c42638a1b0b3203944e083511a51150e2a18977094a20cc51f44a58a860f1c1e489af10661fa425884c713b203944ae85991986253c1d9899312361ae41c884a51296542446049d9873627061e383c90b3248fc0cc49af953225de4b7854312ee1fb41d480e514622a3c2649567284e27648d187370e76224c5058bbd075627bc6048293135d25de690859b078e0f244e084b1098e25dc4ae49c192de27042cd83a90f46559c4218571153527062a18a51140e25bc2be85c30b3a15442a783a91aaa270451095cb2acd35561f3966f244205f4b6694a494a325bc2cd83a9078e0f240729567108e203c52884a69a4334844b74d2987960f242ba888b106a589c5184d2181ca166c3d193c1108615d454d497781ca129c462884b2781150e4bb85431461070e2bd81c294a3294425a896e9a131dac29649778b3225da52dc1992346224c3f745438aee0f2c1e487a10b32150c4098a5a99ff167c3f585c294771d041d081491ffd25de4bb8a3b06fa5522671c3af1235330e2cc80f1078e0f2425884a7118a212c8ff4cad8b4a50b2634c0e701ca2dba115c64504552f2e16b92ba974726042e84aa792f6068a552c0831635291e2598b2c8a6f28bc29b8a469427284c551d20d13412a7e1cf946a95370f241e58868952715fcaf091bb024624cca219364951b1a7c2ae4a738afa1f22530d68b2b29297667f8d0f1bb21c0c7004a4b841e49da51ec0e516890d3e23f8b9884bb0d3c12e84f6945f0e9c25d86c31f7128661cc90649427159c5304a0990721c8c9ed4a01a3c61fd24fcc24f016927c64f88f55042242424f8c20f042a3d1a4f6c2490559279e1b091e893cb1fac53649df8c7224a40208432938b18e43c8866e8027004c4e249c78026271a040c013010127460098aa6936b004c5394875802621d24d9c0131535269e0098a9e9237004c48d4037802600da001c0130005174600985d083db004c0f6499f8026284a4cec01313e10cf6009833c9337004c4da470f80261c3a0f3c01303cd059e0098166932f004c4d942d580260b524c8c01313bd260e00989a69303004c4cb497d802626024bdc01312f924460098910925f004c497435380260d4a4bac01313cd2436009890c91f7004c47d49558026534a0b7c01302dd2076009881c8f13004c3c446ef80261bba349c0130d2523ae00988ea8bfb004c2fe45f3802617ca2aec0130ab9009e00980268d5b1dfc356494d80c64b42328c6c3129917be1bc966c8bd71d5cab045e5871e1cc22eeca532145096619c951c837b031ca33951e837344e4328916908563dca0dac20f21b906ce88690b70426425a0c7d0d9215608447bd401b94ba292c8468219215d004e009801b1525004e51785eb0b52004c00d81b90366069c0c782b92c6606d4671839309420e5c50441b58fea06cc0da89ed094206f44f241b58366286451e8258831f006c2f585a9034e004c0d982af031e1fd44c189f913da267c50095c2831f004c15785eb0b52069c1d8932b0bca17740da85ef03721ea450b94f513da0dfc4cf83c1113622440c78397152e25522f5c5eb0bca17742f78aa32b2515b6091850080272674504801b00262a8c3fa856d145e2a4c4cd856906fe470c1df86ed112646744ba9697281e1cdc3cb8a8c92eb266c1bf83bf1136224454b897a8027006c00985eb0bca17742f79593056a069c671801b071a27b41bb899d145e15ac4e883bf113622440c783c312e9063e0c783bf112a15ac8e182e1132126764ce8aa38036004e0098a2e95430e642b58cdb077d2a767df88a19142224a54bc569078525b68ce91a30b3625b40cb4a91871a4d72544d4192dc9264e1d9899292db5114a8d401b803625b2538c3b1038129be9df8dd094cb160c3e44a6383aa27da4b2c06d0086186c4b24a5f8f723bb207bc2cb28f9016602c821b01ed05e610e817894b30104634401f8f2e007c3ce4a4f822a0c340a84a49873a16346614a438b461d5c3f383b30fc128e60958ba2943f168c50f49d586f227524bcc4bb12f128ce1d08d28819300b40644a278b1a290a4d1c1811bdd10fe01d843e8ae7109c2b9499f933e268a50fc1651b89195e3118656942b00b47304229805a08a243ec57910f91b9e0dc86e69423160465641698b4a05a2507c579283d) (q (ReplayFast.packedGroup 6 0x2cd259bd1d7235e399c7318b3718922bfa753c5a91d0d3a966248af09d472c6459a89ab1611368666182d70ee107361ab83630502073415b4d5583065952500c7570f1a280238cc3910e3235526b5c65d21e532be6b58caf2c5a3682750cdb91b0258b46604e9f8eae33ba74ec3910cc21e4c74dcd4b0f91392e72580cb004d3a662598b2894330de450c4e97a1860c248794e95960a0f5c58349738f5209244b94e91a0e614b48b283112472430a746cb0315de2ab4587839b04e1398e73192690d312afe7468abf15793a3619c833315dd3a1e26984c322cd3a167d38f710206404a740d22504720ada677c52d2ac24fc495b4ced98d2402a673c68706252eb63b087671a96267c72f960c97032e045d6417382e605ac013432ba37a0caa381cce719da36643818d7c99cf4a8c67786f719cd39f62608d709447288c5734e75961e2ef45774e73adaa39c691c85069cdf27440bf4e6d8dda39ae3fa87969ccf2c64590937315e139962a393b49cc72bf49b98b349cc32d2c3818afc9cbf0da4a95432b858a0caa72ec6a90d461572725ce4b004d396e38e91e28f171b443c5916e9cb31e3417d42eb805a0baa647cca9281e323a4f1c64d038115ce891857313c6446272bc6610cce1572553c3b1154d395626f852a9c9358f472490469ca73dcc80a81031f513946a5889fc9c9f13643878dc51c9b0fc4b7f4e4b8c9a4aba724c6a70d423712723c5a501e6391c4bd46eb89be1baa723c4e1280139160b293b69c5f058c7174e438fee27aa416c82d24c938c65178ca097031c0c37b8b809c5f05640134abf865a2afa643c075004d230e67288c3190d36161c189d6976703944894951967636147188bb3073625447174e3f9d565b4434f88fa804b0cec01295109c7b131c1f384489c770e447584e31834a186a708c7c3121917c607385f09c0b27f42ae4df7866a305a6f5c90d2ddd186e30d8dea9beb21ac1bc8399047a5ad4526461b9676186c6c284bb0ad60df4702461b967637dc6c28df50c3638ea6fac0211765186e12483c7072215ac1d987a71676060470883750786238c8eb96271b7a1aac8f186e30ad60924b0c9191016e048c14082af0c360bb441c87311bea450a708c7e70f8603646a694fc9bdb04546f64df98c360a026fbcb3b097636141be856b1c2137d6b0b966e9be3001c400492d86f647223aac7e70f86269c49689810eaa5bba6f6c151001720bc0054dd3873a15ac41e4d4f87560b1419292ed252d35363a789809a971a9c350855c8e0f1c1c4d54d279b12361c6934d0b8c8e1de2683cdf71be63532639cbf32a35311e6238c7297631afc35d8c6294d7308c40f49db870606321e8cbe7234623842c7856707a10f1e1e38df4935f475c47183c291371e5c2e6879c91232fec93d480387e6140a1e3c3c7167606946c2837f17660e6c71843c79676361444883c72c3e2ec21e3c8911b0a226c59d89af1be20e74535837f05061e8404195fd1a0e224c44a8597233a475c8d787d10d7e1aec2bb883d29923f6c8dd80b905b60f1c4018888935f2cec0418d07135e276c6f68397198a352a4edcb3b0aee020c683837f077e470c5f295ad1aae276a488c38d289922460d38dd31b0a4cac2b4889b16762244637883d073a37da448cb3b06fe15a448884bb112259b41e18d4f1bf2238c4d78d0b071a56f2488c37f0ad22cec25d88912cda0f0c6a788e311da24444098d0b18460f0271dd49f18dd374e6c28891072e226c6a68dbb82ba4adc66287f9054a0362662c15d289e1d6469a489b913637aa4edcdbb112a1bb46e9868f23ae53247ed80b713b5318e63192fe9137361444883991989224659d837f077e224444d4e39a8e21582447c805111d31c671c89a89123224454b4247900a091a623cc710e76311a414c829111924760ae891c9c73238c8eb95a89c3b12d40728e1c9c6f15bc6004e358b2e344a6a7c39d072e353a718c3bf1126468c717d567176538b634b8c63920e22322e9cc6307f90f1e1e385d2825b0f1c0964801878e2002715c3c72d8938a61e396b080170f1c0054807878e201a3fdc3c70ff522361e3888c911f0f1c44747fd878e1ff2402c3c710091ffe1e387fe9c4b166407285f08f6f15bc38187b69c4715ec2638cfe9c3b476c9e04e1b888e1914ab94e158b8244da708ccc50b162862702d66d1bed28ae47188ed18465b7a461ca2b118659226e8c0b7054d1dd6ac087749973583465c878705a1176e25d8536804300842ed41bd8d1e06f2631c01109c927fe1c681cb058a27fa54cca07269a478a46cc39d06f6318a405c80b11b129e6a0e920b148928a6b4388e2944712cc361965892b30e2cb36430f87521e8c8d1919d061e2222257c2c5145112961ab93fe87970faca5243c98c8a37421e3c4a515320ed453c856b078e0f2470885af11c20f2c2578a232492256406d8e14879738441be8a790ad60f2c1e48e052725385625d922a9c23162c53c4e0f81b648aa702c3512485004e2d1835706ba1f8ca5880129c03168c26c85810f4e1f04909872506ae0d7400994af0fc537be115817e953337bc54c44a5894a069a6f7ca790b1a15ac1e583c90f464e4a6eec5810bfa1f026e8d229082e01d495b4dc58eb61d442ae45118b021f143e083590d4a1a7c497808124fa2602257c59107960f1c1e4921d11a2) (ReplayFast.packedGroup 6 0x238c8d191d713425b84091967117262104b2d8d77143e348a1a5c01f05b613640c481dd0302169425d858b0ad60e0c1e188e111c6467490e91d7235e2684b70818d024659c43be92a9080219141a58eb323ba35d43d385810ac2140422987132456036c6d0434ba5521cdca59879f1a4651a475042e7acbe4d3450342db8312077416d858b097615ac1e188e111c6468c90e91d718922ddc6ed80e52cb6360440a8d250b4604fc24f42db8312077400f84190b52169425d858b05b615ac1c183c311c2238c473921d23ae21dc8d788252dc231246b6818d025204946be8a1d016e02e48ee815f1afe0e448f186ab152a1bb466180db093e349415e833105ce06eca92820d06950b6e0ee81890b1612ec12b85a90ad60e0c1e188e111c648748eb91af2dc231246b6818d0246287405b80b90f3e14bc6578d7f0a6e1ecc37686f50e020b6c4148d250ebe39aa414c7a30746283444486bb0d7e20a246ec0db146232b21a5cdf1022106260ee8cea824f15ac2c593bf018211540c4834b024e23720eec4bb0b5207740d3481f9302271a0eec81f003e15ac1e188e111c623b48ce91d71026589c8c88123131a1364b3889bd14d625240ee8dce94d715ac1e188ed1026207c470919d11c6475cb13898d003e46440919671137a274c4ae89491a7926f62d28cfb135633740b8895d137a4af24c6c56b0786238c8eb962711da204c40f85a9131a31245ca8a6b152a36e45de8db494d7475c62491af0ad629ac59b91dd1bd129ae8eb8c491bca29ac6f34b958ad60f0c476881313a6238c8eb8c4902be238490e858b0b4a330c06d849f1292351a4c6c56b0786238c8eb91af11c2467440f85a9172a263454a8e42931b16a43f986b717a233f4a0d898d15163aa48c34cfd9a0a1c246814bd18ad6346c4ac8d1c972b15ac1e188ed1026238490e858b0b4a207c66180db1a2a26ac0af8ce1093f1dac24f828c966f1634a7b8bbc91a7234ca0d43539b060d4a518c4011461207e25d881e83bb0774954481f8b52207c0d348c3acbe5164b38481f9186007c2b5881f172a162c1e188e111c623b490e91d710262cdcb139619232231244e98d37016e048c2974b958722057c724481f8ad6162c1e188e111c623b490e91d71026589c8c889d302462e5426c9671296634fc611879f103e35025cac56b0786238c8eb88ed1026274c62491af11c248742c585a90f3e17bc6a4898d0ebe39b434c4b378ebe0eb416b817129664c4406d94971cca137c200840729aa1c642568d4b0aba0da435c868c918716a40d3856b0786238c8eb96272c32464405b8123118633e4297c15f14221aac2c18a0723c61c643c692a90a5a05fc2979616918715ac1e188e323ae4644091962711c248748ce85a50b16007c0af879f1186136495e966f137b1cdcb4b8cfc918715ac1e188e323ae23b4409837d118659b44c648c3abfa34623cfccc301b6057c3ab9561093f14b435c84010959007e2d4801f0ad6127c58a8af1096e162c2d888e311861e7c0d348c3a3ae312458c96e1024646bc1c18e311642053c3d98bd10dda15fc28184cb20a6428a24fc01f164e16a499b801f0ad62e541be8e631186162c55b85b10676127c47188ed137a2aec8eb8813072e31247468a1f1565230e731801f172a16a42d28b370722057c46184d90b0232b495e865d0c8a330c16b96c70fee1f12461c5b311c623b48eb881318923a8c59a88c3177a2ce259bc56b0b1616c447188ed166e204c26c89d30cba39c666182d71cea2c4a731c01f15f5230e0b888c2972b007c2b58afb1cc638c42c585b111c623b48eb88131892274c5ca8ab29cc715ac2d4858b0b62238c4768813034e274c8eb8c49172a1364a598e4f962209b4611881f16252e56584815f1ce24c425bbcb9518922dda718c4d90b020e4438d8a11208e478c925401f8b52007c0d34ddb90822e526b5c0cd1c95347e295852702c64d02678d63d0eb6393a657cd81189233c2647c537191d32362ab9582931b347c6248de891871dac677401f8b5212ec00f879f89a2057c0c091670fee1fe4a488cc319de0e4432e87610ece1dac28d85471a9633a48a087c92c1a4f5c475879f1ad519760af85a52552286c29441698cba0f0200fc4bb0b52134400f8e6322cd007e2d484d10976007c646878b0b6605a4471815f23ae2634750856b1c622684461498d931a281a64fccaf0a6e327a646c5a91d6e1fd48b3401f897616a42689167003e1e2c25d85a909a206442d9816911c2238c0af919d23ae29fc00287372d2e28046464005a0e614248b2852d1d2248e400290c31062217c4a64a7f841a0ada538c24914e126368f186ab0b062804a4b9583092203348dc416982be16940c08249076249240e081691d6a5b546ed852882d348e428383010bc21d6c0b482d08f171f9c4c6401f897616a42688eb70fea057c75385a51d7214b453f85290eb639742a3855709c2122c24880cd154e46e400f878a9d7316a475b87f502be3ae400c806f02fd3a9e2d48eb70fea3a9a75ccbfd10ae17842ea875b0e661e5275bc757198655849f88eb5833614b2759c0c11ae5022e2c6808a9d5f312459a4d6d93425b840958d6c9d4335dc4d08cf0991b3a846248c8c9cc349a47304ea98efe5a5a646ccfd2c5a3232733c3ef0899398e136815f0fea0e447244e619cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc2d4801f0fee069c661932b0ff21fdc29b865d0ec21d9c2a389a91a9609344cf4005803e16a435a81a702be1694995838d2b2e1df43cf87f51cb61c7400282db099e1d6c3c88d4b131a26749244005833e007c2d4877d0fea396c73e871d034e253c0af819109a6327c15b820d0396001417e879102fa3a0484a46cd871a2d7a303c5a30d421a9c30388750405130e2a3953a882304e4b384313872e0e6456e42e788ba4bca0e6c4110fe9067e2d481a7033e0ec400f924904920e340af86b50b4a2a9c0ea84c3019a0a74af9932b2b020a0472e86a90d461aac18982e7039a1d9c6e287f50d9907361d8924902be0a942d495610a5a1fd42038a16833f0b9c2618859143a16a400f8313034e057c2d2932b0da227f450087f7140e285c518852909be1b343b68e5d0eda1b444fe86b5039a067c0388a228d9b1cdc2b596570d9907360af82d7039a58e404a807c94630b9c2d4801f09860c4c42c8a1d0da227f450087f7142e281c39b932b034e15ac322840914461aa490d86cc94471ad41c681cd033e219c945864d03ae56042ae41cda492392c06681cc940328046e2872100821e72366c6cd230e2ce45a686f7169d28762d481a702be007c35a838d0b524aa429684df12ba1fdc36889fd142e101cb0e8e5d0aba075c1f4928b1ad6585a50bc5a9164e5c1a4aed2a909be057c2968e5b0fea1e5c3cd87210c76157436889fc90b316a400f84c3034e1df44a5869d1986057c99582e70a6e1d843b38e5d12ba285c15b8419071a072c04f928b00ea43648418f7b2212455431a8858942f1fe43ea89fd03cd25763b087671cba16a4661801f164e134432e91670a8e1fe43ea89fd133d14de1da87a902be33bca7e85370ff11df63be81a6898716a40d3815f003e1ad42d284c309b204e495e85290c8a25741d88aa72492003c737830092bb130c2d4801f034e057c2d292bd09b2257429444bd960a12f45834a0d89662cba37ac6450c72113a261c6f50b520b9c26784c31d32459c00f85a9034e057c35a85a5154e04d41d89249071a4cac12495810ff21fdc4d489bd813605fa4d4c15f0cba33bc2a385570faa1d9c6a5868d133d1eee17691be89871bd42d482e7003e130c3bb8e9922cd1dde0d3815f0d6a1694995838d0eee1fe43fb9491198614dc3b087671a96219c940899d0f761c9c5d68a1705da2a0a4cec867071a5a642a3852908124a2c32682eb237d14de0af838d2ac23994296961d0c824b6c23e85372d31130e37a85a9034e057c173801f0986459c83985b30fee23b44a5869d10263a8caed8e971d2a44824c6c78d06c25a2c72c93df2d4d1bd62d4801f0b0a069c0af86b50b4a0b9c28486f507622a9c92484cf1d32075409a95df21461c743fa82a5053a43f483b903722de433c10790868deb16a400f858505ce15ac5948a2316910b6e73282da8b0b565c0d3932b0f521e2c3ab8cc30b0a558437a89810d8e391c09a95fa83131f540c447a589b2149c03c92bc862715fc26c87a5034d0b9e1738313105316a40d3801f0afe13643d2c1810b4a394426c813902be4aa49169321006e32b2273ccc329fa03643c3886713390c4e2d4882905ce26340d384d9003e16a40c085a50976133c9c484e711be5a142c087f70d4215841898cc289cf0ec426793892bc616940c084d909ce095c3fc815f255249246568aa701ea197432288c303aa0fbc04d93e50832428c8958a530f4926362d481a705ce136400f815f255232b44aec2b7118752dc04f9404905316a441481a68823565c46f96851c6216046a58e9d0eb61042414c2e7003e1e7e26c81390412057c9548def19590b9e2d482e7034d1c261ce8397172114be29d8a4485cf12ec2b583c311ce209429782e7003d14be3cf837d0ad60f0c47688131376238c8eb9627097616a429787f71966281c3848ccf11a63342297c79f06fa15ac1e188ed1026238c8eb91910246586405b9627003e16a44a588290a5e1aac4dd83bf072e3264541829303962f4a297c52f0a4234ea3cfc56b078623b4409837d003e253c461856b0786238490e858b09761e7a384ccbf19821c2465e48c3adb60efa414c3b50f5206043fc94fd01b21d9ca73932f08fa175c15b92b52af5205631d852c8efb330c37ac7572ac20ed43d48181071a057c74f852d2c3a190407d847d25b602a472f91bf0a6f0bb4945452f937632d2253d1e30e4e1c5440f449f876209240c0838d0f52330c4b995e301ea03cc4bd8a63019a0a0415286ab2a090b9e1d886b502be49244bd80db026a592c0bf42db9d3a1e620f3c583133d077637b91c2831327f443a401f83122c742d481a7003e0b6c26c81890b5207742c081e705ce127c47191d72322048ca56815f0efa10dc0bf449f8b1615ac4d48b2883bb077416d84d9031215ac00f849f0a6e238447188ed243a475c409919113a639c409180db2ce21df420084a70a5e2cb2253c58b08aa12cc25345378b1626a45a3852f86f2230c595833b0df236a4b208b07073a2574597449f83ba007c16d84d9031215aca59849f11c623b440989d31c9d127e5a3858b1352230c59441e78f4e0b6c26c81810b4a16042b084530312330c06d877d255210040f38e9924550b6e0c481dd05b6238c1a5d1d718922cca16dc58b148a2cca0eecafb0313007c0ee818905b60d2c2b583c311c2) (ReplayFast.packedGroup 6 0x1f64532850506d6121269bc6c70bf90b562c18cf504a224ba14cc3b30fce4e5414c82d506b234744c082510ab934763f3870d1f8d0a662ef86c91bd506c614c81b11a1d33ee34f86a5125d308635281e692ef009c40e897690db21b48ff40e181c219da5fac37d19f51f965fa88428eab1f9c3aa4245875e091214cc2990676308203bc3af20b24f2c03b87e496db04bc09a80268fc31f9ca78871d0d422db43cb475587661d542a294850fc21b1c5b64baf89b22eba684c8751b3d2dc619a8b7097d3135c27841b1867e2fa20d7c1af03622222544c6f9070a2a22682c1d5004d2fd626b8bf49a071644a3c491b871e246a67ec5790a0129f61c58a7c99f7312419c933499bf031cb1a951e977b337c5de414d80160532677c5752c311c1e39d87068d4f0e44353860d0f9133a6228863b089104b608a812c99bb1be419d969c99831faca464cbf8eae279265ec13f1535328e0878ae098a715a4600432b858a075c1c6832a90db46944364bd7aa3e314a0b3c167154d1f361c88ca285ff0ed40c08391058a075cb0682ff0f9a1ca45eb4ca3858a58343e64ca1858a0caa64fc347277d1f0e135846a8a9b0e343d487e70e3a53c43e186a10a991f3616283af193d0cae8d791d70f99075e0e587a9071a550c12583af058a0604b0681d703aa24bc0b3956106564ada64fd3ad0f121da40fe9058991f093c5ca4c0b858a0eb40c081c104960e34b068c0a98cf0da41ad82fa987f547c5644c0b8e3a582cb4688fb02ce4f2a604cd870e7234b212ec39d19960dfcad5830f04ba39025f6c39d072e350246ec8dd256d2e261cb839b17112f46597949f18cd2ebe2c094b51c010dee1bd8379158d2eb60fa8238972b0eac9384aa9818e2aa25c8cd55004d2dde2608ae684cf547c06382668d171b0c25b8fb88c871a2c22f40778c8601da105c20b0a4d2dd6a8f8ad295b313045064a538182031c56c468b8d160dd24bbc58112ed288e25d8a528437086c5114b71874236c20dac1b50ced2c9e25d8b2685df12ec74c42eb85de0baa5b6c7e71c212d7e1c68e5e92df04dc4014965886e25ba02cc60b23e500be0178058844f089c4b24b538fda2d4a384c39b0e112ce60028950966f1e3c5f649758756302221fc605087d228e3d4897484870e1c121454d8fce15322fdc5fb11452cb61cd95ee877b0e5c1de4341843a0d02595c39907362dba583c0f129292a5605a802694d712ec5064a638732594a061c0c32c4129564bc8c5c92b315a44ac4a5389662c5a518c45d2c0925761c18c3e851b168c146876b12b928be71780750a51288e57680f11575287631d8526942f44148bb4a0181e22ba24f8d039042e40a24e1d61d1c9526de3b58165064d17e610b85f8935303045f8883a8ee31dc4296480581ce03945b840e190a619c206ec0e101ba20124cec52502fd263605a8a630501014e0bb817b00a638ba1ecc2df07b1257615583268dfb1bf45d7493f82ca3422431d4a70ce1216626c886290a7101c31c852c9053168c14647bb889e112430792608f3f137c24246798bb219e23bec76d064d1dc626f87708eef01ac037942c8d3b1d942ae44e789be139a105c20b0a5105ae91c9405064d03de0b580f689cf1d944e1446990a6140210dc0e501ce2dd210ac46909ce086c10a908888d327c485941b58eb611a20d9c1b3036a085c10e908c8d03428c326c64d043a083c862464da1ea084c85841b5836a42ba303d3d50a4d067e0cf8b6e839b156c0e645dda78a14b22c2d0f3200a458a273c9f11e99129e6e2879a893f134425d8e5288fb1b84ad041cd8ab233a41ba419f8bb62f0a087c4c11965007e22a80f1127d00160cf8b1d000a20a42534005833e2c742d481a7000a129c503856b033e12ec23e810f003e16a424f81cd097616342d888e7104a0ec412486b502de49240ea80cd0d9a036c157829d022201fca83847f0bba300a253c005097616a44f5447d833e2c7425d801f0d6a001423e8a070b52067c0d3810f071a16cc78c88e1233a129c0e68c8f2a860eb416b807110ce1932253c0050b52067c0d3815f021e11f4503908324121a7486c91090612349469688d31a5d11f62d4819f000a069c087801f1cfa133c782847d1c8506e60dc8f73225619bc31d8a5488fb06041c680d929fa330c1da84e70ece219c940847d049a1a041408e5f0f7507366c08d9b11a63672087c19f163a043c002801f0b52069c1d886b502de492409a940b0136134425d9166821f16a400f810f0efa1b444fe81a714022572087c19f163a067c087879f1b2d043e00f85a90ef90016002801f0b52043c3bb87f8821f001400f85a9039a09b48364005833e2c74087800482df16940af8aa6800b16a43fb801f0fea1c743d3800520da16941d895e302be577c553410f82de00142d487f9003e129c2b5819f1cfa1ea41d995e3071a16a40d3932b1986181c06d897b03aa0abca9280b7021e20944db416f800a007cacb92e90eae2604acc801f000a4ba4acb89810e42075c1d9838d0b5213442c286a9055e4cc4a9280cb054a05bc0d345c58b8a25023cfc4bb0ad616342d888e111c6475c45c8a2f1946049c65047778b02302a29bc3eb2a0d134e07280e716d90b6e2238045089d00160cf8b1d0b52069c995801f000a1fdc3fc8cc305b6478c39381890a6d0b6e2d48005003e)) (q (ReplayFast.packedGroup 6 0x293639087110f1a2932583c7910cc6138c2ae4aed83a22602570d0730a1a45021c3c3870ad6062a04bc1f7012e01f256ec4d1164e459a56dc5a9083212dcb8346658cca19ac2ae419d8302067256bd1d70ad62952550c8e323ae23848ce856b29265324627941319092a7e89a850d20c50bee1d8818125a61e2417d4a55a9925b5c56b4a4d93025582513c1f923611dc63b88528837b06f45a64a0b80f202f24c7c24f255d04ee26c813a92f32d24a4f8c80929f085c95848d3825a065a400d49f18d5082e912820a8713001459083891591127624e810f0ad60e9458346e997ae358a24ec10f093a02bc5cb44eb96ee328a192c13502fd04b602f812d0315043e057810f16dd0b460b2876d064e1924296410f8b1e13ac65340af815e043c65340af815e043c675424d8dd20b420fdc7a9030255941268cb883c744dc8bd90ab275645520a1c403228102f61e493772ac102be0fd810f11a62c740578a2712a216242d484bb02861dec05e87292d0a478c347856b14ae238c45c898f1ae1075e1c681d68287050c1928d928287289c4a88589097615ac4bc85b0817b0e343fc894e815f289c4a88a0b071a02bc58e80e70976540c473882511c204444138007017a02e44688589145a34ac6bd874103c6135c8e6850f0286100c4004a0b9b262c7419295cd078625e6471938f1b29078e3a081e2840f100c29989c90d7214fc505956083f7043c4bc40af83020b140ae895f26ba53d495b80af040e07ec07d4a27800a25e658e897918b5256652a8b1e929f0ed40c080d929fa539c31f824d0ee9248e6048d26923b1d0458943bd8b1252841de42858806272429f8f6a83c721ec437833703c60a1454f48d3821e365c2ed8b1c917f3a5c8394133833604ca40bc7390e922c3a3e9c5ff1c591f3619a87d28d7b0e342e441d783ae4e421dec77b188e1d04628432ba31244243c0917a85ff160c3558c2a8497092c957410f893a322c087849d15cd043e24e810f06560ef459c8ccf0d7a12ec2d988ed10260a4c47188cb23ae23841da81810ad6589c8c896191356048c05b80bd0f9a15ac2d383b51672095c2d4858323c61aac376872905fe135c27783d50926450c22984590832340c3c48e7f0c423d3c8fe8bdb03963a3a17fc2ff19251af62d487f70976281c35e85b28f9b32443e68bd48d7b2384471919d23ae289cb138cb68a43526cb1343bda93e30c2195c49d021e0ef435e8b39117e1624469837f102e238c4768813052614848d78d330dda314c34791d70ad20cac8c8961917a6048c05b957a91a70e341be950311c623b48eb881323220a4c290812317be326c0e593908d7b1af41be949f0976162c54b88e311a630bc8d78d330dda15a48328397185a0b14a7a942b20aa2d8a1deccd509762a5c47188ed23ae204c461895919ae46bc69986ed18a61a3c8eb856906564644b0c8c99024602dc1de957b17b9230ea518c32917f0e34a8188e111c623b48ce8813144e0a4c4d58cd917c232740e58ca08fa71d0449147538e7253fa360cc6b1ba6378a2f8c4d902be32b446192a8893b15ac1cc837d0b16490a0decde72a22320a087c49d037a2ce408785f115b6396c60583250ad62b841898add15da2ddc36045f1893a06f40878afb18160c942b5839916722c345a483818e9253fa087c1bd167212741c08c8b1cb6302c192810f0ad65b6c64b86c119a50e0659c83810b120df42ed8d190fce036450386b90be233e21c0cb391cb6302c19283812c5a372a1c0c37d2c5a26ecb278d3a837b0e045738381093a2bec38e838f07322b4c11e87530fce387ca7881bd16511d4e1be8b492ca6255c3d1889302464ee444446c18e9239ea1c0c49d0702322c3608951186201cca5146c18ad61e2c4a78c312db620f235ed49f1869128664294a3169d127624e8c8b0942153459c8cd1192e0e5c1bf85690b12490a2a6c38d03020eb4162895f2c16583447d44a195ce33446188569107a0e741cb8cd3123a325a24ec54d1672127425045e98ea65aa2250c58907321b6c68b449d8a9a0e6424e8b47056e072c25045c98e4635bcb79879d0f2e0b2463c449d8a9a2ce41cc8589093915361c08f9d073217241df4495878622fc299438186fa2a82192c3b50a990b062c185e8857f19f463142bb857a0e7c526849481d3166c3d183a5047a0e04a8f883523464674444968905760b0415f813f064a1cdc3e986c10d7a03a266fc5770f42332c02494b92d9d2a4e2bf8a9297eb0e6c5fa4c0f84323f3a4adc68f2bd52026247880907e2256a0bac011001a05d218fc29f063d28e61c98374938f271c51c821d041e436a51cd0ad042e422a4e3d10b2126084c85a47dfadb23da2399c04f07f51a4698c95c10e650d8e1b183690641099e3b996c70c8a32b20dfc359181d03b61658131286503a611e838104ce337c9e08691037e03b4074888e8fb315c451c4761853e0942288c4d90fb2168c4e3881f0ec21c4c67a40818fbe144434f86a50e2626040404d4799d217f2615c38f2de230aa3efd5470a22377439286c9010117462d3869f0d4a33ec2e894fd13021ee49c647958fce4e544df871b1d560d641ab8fc70d3e24342ae87df0c6e1e5269fd3951c7d34f68eb96d7030e14e46fa4cf5acbe347a3ecc7251c99141650285830f4e1b1c3648cf51302266c2fe84db24fa) (q (ReplayFast.packedGroup 6 0x3cc5b685a900960ae4b2e80992afa0f8c90d823105f90136017807d071e01340e88057256e05dc15c81172ac21b24363878905f60bf41648aec822f4adc0bb838f2afa59cc08b812f2c52289c3c4412f82b605541d88181132e26441278774822f0e3c2d383b11e9e1b9c17d407d8b5200bc025804d03a255f402b92b702ee0ae403e87f901b2260438b86e52c52319c99096af132e035405a407d80ae4adc0bb815b0b52012c02681d12afa486cb1482fd132e1fe406c9377046616a456e844d089e4f7c240898e80af03cc07a8b6d28150136162815d2c1e4adca0580f316d9012e3fc94fc805f012c0ce85a9005e05f402b804d05a6012c1629633005e015c0ae92971a724c943bd960f02fa08044af81810f1a089c3c7807d014210648849155215645ec820862702f101f60229109215645ec10e81e280af0b14b19817d02ba4a5c100895f00ae0bf402193f707964c2a02bc2c502ba4a5c100895f0dbe4d2c5e5402f80960b140ae960f030200bc69c895102fe048c097813516da2a9c12785531a9e0ddca81856b240100be02582c502ba4a5c100963312be06742d487f303a205fc992876f263604e409a85d903b644247bd9083230e42ac017841907fa045a025c19d0096015c15c809f01320f2c2c589510b52132c03e8ec522cd01f62e281ce80af0ae402585a900ae01f40de95b11d0d015e15c804b033a16a403e89eb0e221c8c3fa805703ee19b474341d182be0c941e541cf94d612eca0984bc80fb06742d487f3077a012e03e819d0096073c15c404d85fa4fe402641cf8b523b14ad88adc80af073c02b404b85a601f415c89eb12a20834391877b033a16a4025817b0126027c0be8099238e01748dc82c30fea420c8aa81e30a1a0742161c72307620604178924106ea4b4c12780cf004e0484b309616809701f415c89eb0e461c440ce85a90096015c0fb87930cda2b720fbc2390fea2dda02bc3b1030200b4178924105ea3082025c9eb12a21c8c37685a9026a073ca0587f515b644247bd90ab2082408402b881b226e1f1c1f5804b093e2c920e8d36b231106f62d4819d0fe904ce268848c80fb0ae40ce85a9058658a41e589510b1606f4afb81392a622d8c09981d10ad601f41a28b270b6101f64cb80cf004e2a9c04981f700fa154420785df17ad06f62b5858b0ee625442d487f30b5e2384471919d23ae06f48c391890efe44221e5c6b502dd0b0e15c819d058625442c583cf2bee04e42b583cb02660f8c1a285b10962081459343e3abee265c0138093296d0d164c780b706890f2e0ce856b0272162c4a8800d01320fccab880b7068a16c425883cb164d0d162b58344879f067415c82c30b161dcc4a886ed0b521fcc2b585af11c2238c8ce91d7235e06f48c48739237612821c3c1cf0a6d0d1647191d715422952161c3b10b4a057c92486b50be205bcb2b925f026a02640e789bd060214c42a3855709be1cac30986192cea124c9738238837b06f4a098be0840b0f9cb3796a30a9e5b34a52817b01362a9a0cec7a7071e0674162815d2c1e550c94b824f04022db417d419d840a0bbc10282c3033a1c7460589510b1215ac2d888e323ae1c5406a85a9099e3e8c1e78bed073a294a161c4bb040a035415c819d0e3a302c2d484cf068a0b0c5fc43458b6623b440988e1233a081406a819d0e3a0ae4b148c0b0b52133c16195db068a0f8c91e8387025e05f44bd968e870f1c74b1489270d120da416386b12b6625ec3418a94868b035438e8c0b12a200741a2837d17da0efa1a2cd772826348a161c09f0cda113cb4787990c8a03d49144205833a1c7415c9629181625441c78a65058608141a28b270ad616241c385ae868b067438e8c0b12a21624102856b0b62238c8eb82b92c520e3c53282c30b520e1c2688345079e0e5c1ce8b12870f238c8eb88e111a2027c33687992b6a1cdc20084171ed605fc26b812323222c62102c4bb04090b0eafb94f9041204cc5538489131e265a160c6c11af508161c7819d0e3a299415c9629058257dca7c8c7b04120b0c0998aa7091208140bd968e858316cc47191d711c223448ce838f033a1c74532869f17b60b0415c9629181625442d48c2b09a2511c1a29121070e1e648ae8737284a5a5c8a0841d1b550e1e1d88233160e198c11695b912f629321a2c2d30e3a58a41c78a65288e1a7c5ed8461041a1dec3d7916321e644841a28605110a484448a843f0e0a40cc1c386d702ee2f7c45f4c2b813e19b43cc95b50e6e100420b8f6b02fe135c09191911af5302e2d2815f0d6a2a9c09a95e905f927ae1d885a502be492435a8aa7026a0264a0547c78aca540c26b933a8e2b30fc58b419d8b521fdc6058951057206741dec5a905de27aa0cec38f0b061f1438a8bdb0f8e1a7c2ae81f911be1e9c1d881810b5206741de8b27013e19948d8823905ea0bb4610c375049e265c0bf43bd8ee645cc86790fd06160ef20cec71517b61a7c2ae81f90b061e9c2688475013e19940ce823905ea05fa605c5a502be1ad455381352ad60ae21decbe10e720ef45894be1989a527c5874387870e310a5efc1f90ab92f76907930f0c8e14b25edc5d50bae30825cac5b50d950be61628b95005a0be2099c13312f52f5e35782a6949b48f415647218e4229344c080d897ab108c8a64bd38a8e50fa5bbcd0b0f35) (ReplayFast.packedGroup 6 0xac606389510b120ad40af9561005e25742b580bb0afe16a4025897d0b62238c8eb8ad7016e062c09195310a065abc2688d28818f057c1da85a7017616a400180c709622c9c1f382b10792386c22496090136027c94e95690d4a123a158c3e729fa05bc15492b710ce4a74910848f0f725c12154c15b02f652920b7d5610b4e05bc133c177026e04c455340c78176057c001856b12a2162401780c704ce16c44768813055202bc1158b1c85534adc2d380f501e6207415480ed0ba21da455395470bfa200a154c5890ad616c44768813256e03d4079881d0792000c1da85a72ce609c4b37953109ba17f455389d11e9e399a138c5a909a245042018b1515e6274c582426782be25440638737017615ac2c485a70f52060409f815b02aa16c447088d1040a135428941b9837227142b940c782be558406382a9256d08ae4a48270818f057cab080bb000615ac2c4813f02ba05dc0b780af04162b2456f8b1f018e2c0a105c02f06f60c4c83242058afe158422d8a9282df1b2436385050bfa0d64281927d07e226020afc0bb040a25442d2815f257a099c4bc816f041612ec2b587370b1a16c42d588e323ae5274192420b84ce02ec102895102de00bc4ae85a502be4af439b89790416291c511839d2d2e24ec8ce84b3159a2bd461185cf19bd082e13380bb040a25440b785a502be4af439b89790ad616ac1c48b1682df02ec102895104ce00bc1058a11026e04c40b782b4829b053411584d90b4a057c294865d00ea03ecb2f845b015248bc1534267817608144a882b5029b13642d2815f0a520ec4924865d00ea03cc0a6422b89b216940af8529257a19140c087a71fba11642fe965f2dfe1974242964706ae2992105c5a502be4af426c852903021e9c2c092f304160b5c076865d00ea02c44bb420b8b4a057c95e84d90a521604133850109fa04dc098929f04562a9c9e1820b04720ac215dc57f030216940af84d90a524af467887ad08b24bca148c9d31625095655185b08297002c0a54205840a0bbc2c482550ad652742d888e323ae0a4415d962718c90aee0178c55142630da148c4a113422f4212ac20505de16242b585b111c6475c38a837d2c3259b45298b2e840b16241028979139e527c62d4205840a2d245738b1d11b22b4a102c0bb0b120954148815d01da15ac2848b49163a0e74b5c895709622c9c0918204826715fc007800d026e0fcc549817f0aae00fc04d813285232c34a4f8c4a84ab162412a8291097615aca4e85b111da204c4e98c5a852309544bc83e3163909562b5802f09420e8c3a48e7b03cb12ec57d414d903a59ba063c39f057a1624198874105760c5c2a08880818b1b0c57340bb818e02ec62b80c7094a02ee1a880af018e0b0412a84bd017615ac26583c28177330c06d8509015e06442b58acf12c22cd4571833b0732298c11e96cf12ae224c06280bb024a21bc148828b0d7255844148737161221fc0f2814c84ab0d44160802f097a095466144bd86a202bc1bc80c712a2162425e8acf185e15ac1e9c39907a512f6a4f8b3286a3031c1a88c57018e0d44252d49f16310d4606382c1005e0d44661815f097a2ccc2b5949f187231b41e188ed1026274c1498c450a622f321a8c0c712a20d44400802f15ee2cd424f950286a3031c1608cc5166631ac2b5883d072e3512063c2c1005e031c6618351094a13c4297825512b232a2297ccc3005e12f458f949f18b90d4606382c1198615940178351015e095462491d7112a238c27883c304e309c457444f19892475c47184f084e30e64531827115a90d4606382c11986159401784bd0a6e0d444d78c4889e314bc278435181b612ec48f83508a6f057c29b8c4923ae22544e983c106760a3458745378aca00bc563858b0b5e23b44098a85051a2bba25eca43072612f2298c76b1a69132e1bc88e311da475c40983c113760cec461425582be0ed43c587570bd63a7c1c992a904aa1a440e68989289d12f61da8cc525d21d5c12a81cd2551127e19d9668818f031c4a885892a06238c8eb8c4929420d460178c3c818f00bc59d950311c6475c7528b3b2a06238c8eb80c7189202ba063cb3b2a0623b440988e323ae135c2c485650582169c3d48181005e0dec624818d158e031c57a8a8515de05746628afd14f22bfc2c1965305260d4455e8869150e34d42298e388583127c1608b33093f159424f84a51892475c47183c3163912960178af1293e30da24fc1e3005e127c8eb88e30b162912250c02f1602527c620449f98922c04a888c40891b336c4e943e3a82646644e943cfa7ee0bf21e5cd9d2a3234ba1dec4a52b7900be169802f09390d16b3496e28333224c44a91d723461e840cc81af02590c9662f8ac92b52315217dc2ef14ad0bc65c78bc928262ed2164c397171d0b0e17785b0852f0df40e84225aa3234920fbce570f31078e2c683cc83a31c241df41cf8ebe39120dec4b105de06764608b2682f3030405f8b60825f0b14b07804d16d9015eaea8674809b0614647402f8b52069c017804d00fa04bc07980f516da0bf402b82310571015e026802f00ae04be03e83b1256e05dc17e8c6705721a241128233055a35343cc407d8e221c82026c02f009a55d41d887a9030216a4b0480f300fa0e3c15c8099052e273203ec04d00fa0f2c08bc099057101f6017804d2aea)))) (q (q (ReplayFast.packedGroup 6 0x39f42d988e323ae26846b842058706552a0cdc9a11a45040e2829503093e040a0cac0050005040e2788d7a81df0e6c164400781de000c00289510b12001c08185690976055651585b08207000c002851312a1001e0778003000a25440ad89c10b120e142b482d31afa2c7c51a8c711ae612ec54b88e311ce475c8d788b52dc2063410287b50f66048c09480b70172359c34786ed08065a041ea8431085e04940818007010e12543fd819a81df000c002895105a616a4077819502aa2d2c025856b0e6e0f0c47088e311da487446891d7102631244d089d31bca37346af82052d9636b406d8284832b03bc0aa8b4b00422f120aac0ef017715ac00280bb12a103be002895105a616a4590856b2dc6238447188d123ae03bc0258737097605544d08d75040a35a420183171ed604fc29f8e0f256d03be0028b9b040e25446cc856b2dc6238c8eb8b2105a60e0c0c68155134202e40ca82051ad25b8c47191d72dc22384468921d146e16243e580e501de100c29989c91c5214fc22b890f0a1e1cf436242078ad600144a88b21211e2e6cb7188e323ae2384468921d0b120b4c0aa89a11aea08146b480e7040d059e16581668a272d1c4e08b448a0b2ce400141fb8b4e07ea265c56b211d12f631e8326896f030462a44b3acb6588c69844a592fe3602250c91d1699118e47d879a81e303c4575441589822e921facb33051e2c321eec7570f350f261ac96d286270c4c6cd87411a610e960ab9368848b169c06c82450ff10e866ca8d7b2b5a33aa1cfc10f2b5a32ea1c4c38d1add0e1e1c188e3113a23b21bdc2c52c990d4e3618ca686a30e841cd8d2c868b1d5c68f84148237046c549409d813a0e1a192c7cb12450b961c182e4862f1644a0a425987360962189c50918110bee2308ad884a3154412842c18b265222158c5d91a11053e1cd814e855306045384271821e3222136c2d30939093608f824c8497032c125425586d22632012c37d004909462a4835283bb15bc0ee420587ce5b844ed8123016e0814a9886130455082e05b868f0f610816a98966f09b61cb20efc4c1293506e62b28840836f28a4a81419da17644b49829062833723e432b4195a50e2e4c6728d731aea163c405416982d235ea0b7c1b712e105a60ad8d9482bf468c44989d282b7118ca8141559afe13c46cc414f87520e9465540ed82ae03b20a6c4c104a9000e001906c828f0e9c3454143896e050a077c0ef028e065208dc1850409031e19c8c2881770cec1a2403586f21cba001c2b500060bbc2d484cf018e00d400186b301ea02ec079881d005e057c2d491670ff2045c879903322be458c17088ce822f053c4be9560818f057c2d49609000600d406a84cf05de1accb47888322bd00d600180d502be169c3d480bb030216a42c084cf0236031c08b83ef006a03cc0a6897b0336558407684dd0ac2114c22f967305de16cc470921d11b900d62d38035076a330cb0492b71416265c227824f1e9e02d4b57845d0bf9045e05d811702aa136432e415582be02ec0018581018e046c08b814d2ac203d4079881d02aa0114ae8897b07f62a1cabe4155a816045a0a6c5a70f520604673856109ba136c4bd83f51301045e00182ef0b52133c06a815f005e330cb0492b712a20574505858905f623b4409968f04e1031e00185a902be133c05d8581018e045c07980f5103a216427f81552949045e66182a9256d031e05d8581018e03cc07a881d09fe13744bd81172815031e05d815f000616a426782ef023600bc6619609256e25440ae81771416162428182fb0e4a1c4c47188ed1302475c40980c72ac1046e1da89bf0fce0d6406c94fd1a3a29644c040c7aafa06e40b486e8800702ec0af802f0b52000c136814d1985000e15a802f0006057c05d85a9018e0f241c983b50b4e1ea408d92b701e603d440e818b029e4a64917922d04561374099929c829f25f447840c78afe169cab0804b12fa25bc01a85030a020fc426d8980806b04c40bb8aa68007031c25d82b502be053c1e483b50b4e02ec00192b701e603d440e818b0e4a1c4c4c082510bfa3d3c01a83e72cde11340aac4dd13a100d60af83b50b4e02ec00192b701ea03cc40e818b0e4a1c4c4c082510bfa3d3c017814f01b20f7406d83c9018e25442d484d102aa4a7c85182b9041a056c03f915f212a00d4413415b8b12301a0aacc8d2459000e0af814f079202ec001857f076a169c3d481810b5205740ad81552ce655f41028557067a3d3c0b783e7089a582407989d082df053c0af87a90b4e060405d857f00060574abe967302b605541028557067a191c1da8f4f005e16a4268819b02ee05ec4c882b907e608e49b381df2b05053e15a80bb02de057a063c14f018e02ec258819d168d053e2b589510b120ac40a7820a8457585c916420b815e057c2d888ed10262c7410587590455053e0af82b10792031c0a78950831715fc280850309ba0fcc553414f805e0e4c4ae856b0b12057c1da85a70f5202ec2d4811b256e03cc07a881d0b62238c47691d7235e2b5c40980b70316053c26883e72a6259bcb0b884f09ba2744ada414f805e2bec0af92b701ea02ec079881d0b4e4d9c94f83f321462a9c0a782dd01da2c84b3b8d5a823715fc0c0815b02aa046c10292d306ea155c127881d132e0fcc281884f2cd60a9c245803f1e35) (ReplayFast.packedGroup 6 0x5744af89252b29000e045856b0446000c675408b8006001c68c4003811602bc05c85052a0623848ce810f282615ac47191d72dc2048c8d78003006a16a408b8c2323762a2c3768b030a06066c1f981a72642153c26e812e822f1414a8188e1233a043ca098d5a821f15ac282950311c6475cb70812311da204c8d783830b12000c01a85a9021e46ec3768117277e049c990896f0a9e13740d3812f82d2062a093c007024e274c6a04117800e0a44591410f800e36744e98d60817302e42c683cd015e1414a8188e3021e365205cc08b015e02e42b585052a06238c8eb96e1024603b40018383006a001c2d487f52212069c611815d14de2b6c0bf81331b5e025413c40b98a0a540c0038b2314562d3a057c08b022e02bc00185050172540c50988e1233a504c0ca8d3a817314142c6856b0b5e2384476919d1026504c0978b02815f045c0458035000615ac282950311c6475c4ed96e1024a048c01988e104920e441d58581000e16a40ca8143142602e4057934d0fee1f2428187190d42140447d84db0f32352c0fb863d0cc64dc4829819f2a4608545ac40af8006065401a824907220eac18185810b521f1490987131a960804a9180af02ba0bbc2679077219e018c0d6814a815f02bc5c941438b1a0f3458e41178116000c282950311c6475c0038195022e26846e5410f9846001c2d487f52211022e282810f02860de42b5808a828706dc6bd410f8a0a06dc087412f86f25172087c0071bc502ee206852c815f10542f7407daa322c0a01ac505006a04bc05d810f0b1201f40578003032a050c1ce8147097615ac1428cd0828f01f457340bb80fa02ec573412f80fa04ba0a1c07d194d02ee2b580ba821f01f401a80af036e32ea05dc58d00fa00d405784eb0b62238c8eb8143040901f605d85db00f902ee03e8035015e02ec01a80af00fa043c01a80af00fa051c0018b3911de05ca0a3c56b0b1a055416140bb874e000c05d8b390ad61d4c36181471f722c542588a231182056a0cfc15d064d065600385a9153105ce59c8b47168a06dcb598b3282b7000c5908b1f2d6602ea0aac379074e413205dc003167206dc58c407d806a02bc03e80bb0732000c59c83872a0502ee03e8035015e1ebc05d4127800e049a03ec07d006a02bc001815506f20e6459c8589130d05560aa8003000e16a454c8d9c82ab00d405780031672001c6ce8995094901f601a80af05a6001c2b58003167216240aa807d143213046e5407d967216242b5807c82ab001c0018b390b1200d405781279646001cae48d770ad6077c4ed410f8d86292201ac007006a067c55a803584da00d4087812702aa14140dc8cbb02b633442b4884082b715ac1d48753199e5acc0014155824e04ba081c10314f9049e265810f95ce132408b4035806a049c0978cb31426043a097c00719a5049e0ca8be7234623841e895031b79045e0038b48806b2c745948567006a2bea03ec0071602283450c404b82e614aa003c7a90b52045c1d98007005e578c1c68249000a008402587a9022e001c01783b32bc6008459c87e120da04bca8182af11c2238c47691d71172204c026807d2a0226ac613407d963a35c42b580c1024e11c45f18d7a809b2c3469596271a75012e83681810b4e5604025807d2bbe25ec55381772bf620644c0804c825f09241c683b30302560415785a70f52578c2c186ab17b6551c36688a3063e2a9a026c31f0559012e3fc804b01b255f43494021871a013409782c52722583c68240078006001c59c815b1a2e05540f280210c623382010c117000e056c57d815500422dfc2d48dba82d325ec125899682b7000c0ad8117053205540038b391a2a540c476881305260abc5f5415b82aa001c0ca89510b1233e457d8567098214820aac00719d5045e24e800780062ce42c4906d000e0b4c2d4816906f207ec2b58155198a082c0ad82a718e20b2408b81bd0b62238c1c391d7235e0e5cb7089db0f6a34ec09180b705a90b266a28a97072e0e1a153c0031672056c2b5858916662c341cb82a684172d1c2468d5a82ab15ac1698007000607ec1bc8b390b12082c164815505950b56347889685970e7c1cc8387152d0b260018b3902b615ac2c48b3315ce0e64153c1bd050b0e1c2d8420b968e0f4c6684155837a05520b4c00320da001c16981fb050a02ee1c1856b00062ce42c485a902d22c7405d857f152e238c8eb91af14fa276c10587b482d3000c0b48b38850b0b4c003800303f6365213cc97b1c9507ee1da87e72d760e443aa94fd0e9e07ea103cab901ce2dca078c0e501e1053612580a904f1040e2ab8dd0817715a458e8c711ae101ce22c8874800f000c103837920da01cc003810301760e44502814d0ad60f0c476881313a626ec6ac8ccf05aa057443842078176364a081c0030176040c1bc819512a215acb7188e311da475c409814d13760f0419c9627196a0abc60a414d81762d12081c19512a216242b58b1f029a35ca039c0730006001c05d8b3923c61bb44bf8dde80e702ec039819512a202ec2b596e311c6475c7578c492c4e36d2039cd7d000631240398b388177040c05d80028287589c6594103820641b40038207163a000c25d80050d562ce42d485b311c6475c2b596e113b6048c05b82a70aae116c115966f07e611cc6b28997028629ec95b4207963a)) (q (ReplayFast.packedGroup 6 0x470c37683d10fba2ccc0ee93fd1689008e1cd81410f5e0f44ad68cdd16662d140118b490b3e51bc58689d30bda22543ee83c682830f440a08b490fd62d142bb8b1d128a0e6c1c5896b03ba0efc5998893112a1f748d191d7167655442ca88d2828315dc1c5896b07522c740118b332b5a06c41df8be5112622540eb91a3233a475c5869689278251dca648fdb02820514187825d014a19f40198287048d008e58e83a90b360f444b5857903f62cec13881b128461f3ca3b87430046095ca1187cf0c5615dc1c587a12b7e0efc5f28701112a19f43fe91d714fa240ca6484d50d2e1194434402380462b4a138c3d1163a07ec59d9519161a098e0eb95fc84a7056c6c987ed1b2909169e392b7264601e49a09560847b0c941898d8883cf131c0cd41d7858a224c1de889483a70694177418185de06040d28b648303316c1cd837d18de16541778ad303ce312c5018c8105720ad40c083ab03ea074c0d88c7f0afa1fb40eb8835234655440cb820b81b604fc69a832103fb0d644d989e683af0bbc3f693bf1892075a0f3c37d0b2a0bbc9d381491086211c42291d7101e23549df8c650af6546464087eb19fe388c2588c61080603942568b9913b9075e6358d3f18c9074e1cd896d2bf9060617781811896280c4ba8c810e6e31ca0c0c2ef0b9631fc1cd8595274e05248d192d51126048cafe868902e632020b6c5d502d9050e0a1810e822f430482b850d21c102be91e8b9480e3060c2aa855b030a28bc013403586da00b417b400383fa00d40ad807101ea045c001837d030203049df962d1076082c41281f5136e02bcb6580db2b9d06061d8833b062d03d602683d0815f25440ad803503fa045c00180f500120e6c2ca87db04160efc44991a32aa2065c06d813f015d01c603881a681eb0e1419d838080e3056c1be803503fa0574b6580db00e2257cab083270d720784155820b24da26ea038c03503fa5b2c06d815d02b60df43b481d7047a33ec03880f301ea551c49781e700062a1cb1981a3004e0d640e98a650c1a2eb2038c15b06fa00d40fe96cb01b6075c038837d05920e1c14c804d0732476417f407183fa00d40ad815d2d96036c1be81d7047a33ec3b48181067606c41d7807103ce0e3c9ae825301f508f601a81fd01720b0c12282c9022e0e7ca7686b9067e0b1449589350596545c4378813069210320ebc03503fa05740ad823d01720b0c1648117067e0b149d881390596545c0f081d7081a51fc17d423d806a07f43b4815d02b60ebc1ef8117000600243ea8263125e17f450291e306b2545c190820b03c20e644dd889310de0a2c11e82d506760c7a131c0ed02ba33ecb748a3106d23df4013881d2ad500d6131803504c609c420a826283fb07f413183c3082b013416443c3878607f41318271866a013420a41fd83fa115c08b420b85320cec13841fd809a0f0c164833f0596082c162932b034e0eb4a7a965d03fa103446c82fb071a072c9d6960d27221bb43c481232bc20b0a1e1c4570785127e2bb8a88893b110c02283fc83ef19249a5400186161b64356874b000224844308a4a823b1e9cb4c9685023906c60d881f716fd06c6675839b06fa46a457d401389b215f43d3859d13de38045d785610d06004c43a899b14da19049a84003800606c224ac00318b11236001898a88e3000c52e445780062422004c0030011098e00182628863000c90c442f8006487a20ac003161510360018ae487a7000c53a43d180062cf21e6c0031bf90f0e0018b1a8763000c6e043a7800613121cfc00316610e1e0018dd8870b000c5be438180062ee21b1c003176d0c7e0018c3a862f000c67b42ff8006343a17dc00315a10bbe0018c7485ab000c63b42cb80062b0a164c003167d0b0e0018b40854f000c663429980063322148c0031b7d0a160018dd684f3000c6a8426d800637ea111c0031bfd082e0018b42840b000c6d341fb8752166c3ee893b1086546c0cb8737197907de00181a51a19079609c87290a01078e84890ff042642ca034c0692b0d077e0548a76837b327cab3404b8ed6012a0dcc767232d06de89093e11f45066e2be87ed0b8506663d587ad0ab906563368667056e05ce3f581730315020e2be808283170ecc9f941739a9a521a0b4c003183d056e0018d8a8047164c1ce87a30aee332c8d1919d2d124f04a8d94770a16008a0aad113073615dc1be957f03322cb20a5c3e72ada1ee427e41478faa28c443a414382862dec37b8b8282871be437e412f942e1bb4474910522f104663eb876b0231049e3ef812722ba10a48964127885a591208bc00315f22c6c19d8b3e821f2e045e240b980063482057c3ab03ea34d41b1876325ae0ab2045c0e52b45020e3f689a6809b000c041403580062a92017c8170941001e1bc80058b2a1f6a001c0af03c602bc28280070ad2000c1d183808007000c01780350492001483683b1011634aa003cd95163a15ac0578003005e00d4124800520da0ec404585050b12001c2d482ff1cfa16c447088e3233a475ca09804c815f14142c4810f015e02e41cb86da821f001c70580af0ad6000c2828589005e001c2d482ff021e372c17d8520821f000c003802f0b520bfc05780b9072e0df42b585050b12283483240b9800600bc01a8249000a41b41d8808b000e3572057c0071b2d022e1c6854d2a86) (q (ReplayFast.packedGroup 6 0x15b40c340fb81ea06c41c18223054e056c45089ba81cf0a9c07d80e7256e12543688ff2833f02fc69e41678012478c0b3819f08ad059e12482a907221aac8f18755059a059caa381fd019a37e4398419f8f1a478c38685830e32067c10087610ab9077622a84b508dd054e84a815303ba3d8a145ce091be63562143c39713a60cb415e96cf112614e4444427184b22882131c62f2665097605f84b684b3283c02796f6848f1c2c0ea8a82800318cc00042438d4a2a3210fc0452591082e7e483f9008a05fa0feca050e262e8a0fdc67119d219da0fac1f51e823f941088fd683eb07d479e82131e7507d610f8c0e81a3034460141dd88423dd20aad0a32d7a350c7a54153885a2f52068cb2b01a10516a588bba82830d4c6cb40e986ae58da071c57d0d4d03466148c2703ba306a062c5991359004ea2383f923722992002c01f052203440d88d7101c636f400280131a7606940a08ba480270a4400f80e31b7a00146b880c5052203440d880e90666304c1cb85cb1b9215dc1be93a70b2a052442192d523ae46bc09194932992319405b81cb1032054c5414005852203440d88d711b8e07d46e58005028a34ec0098db30f9a28cc6e48ba5076a246a0a2c29101a206c40d283af174a246c1cd859502aa3722002c1f51b960a4406881b106fa0cd419f8d3b182606941d78ba512360e6c6e48577107a00140a241f586fa0e742c994310e72250c1dd8813067e594c4dd8c13028b051463240e3803e0a446b880e31b8e07d46e580c501a206c41be87070b3634ec3ed8165058a32cc9db95170e6e304c19f83ba83eb371c14880d1036235c41be894b1a760e5c19a81a51b222e92071c2910b3a007c0718dcb0fd60f740ca84cd03af0d142a38cfe81c70a4406881b101d2038c69d833318260e5c2e58dc90aee20f463281a5174a11b40a2c2af196503461698d71000f06c4148801f01a236f40fa81a5174a07ec6e380e90672304c0038db3189220d48d195dd1966051415781d6800f07f40038cb283fb0a440a287ed1c76075a0fdc0d11b7a0a440fa81a5174a16541cd801f11de33746e58dc90dde20cc63284b1017e2eca0facd3b065a03a2068c291018a07d46e3833b01a2007a0fac0e9065a038c69d41d798ca0df414880bf01aa03a40d28339174a304c14887ed0afa280c6e580e903ae210c8eb8c49030e36cc17082dd2d821c6c1198f8c83af07d41d5968904164f020a2c2911406372c1ce8dc90aee20f40748c6506720abc609414186fa0a445018dcb0752172c6e481d7077d038e1488a031b9606945d280e30362172c6e482631ae1038e0b282910b3a1d7c95e8db30a0e06945d28a031b96312441a91a3278235c414881a5174a0ce460981f51966038c00f40e99ae20a441be81a5174a0e6c1dc889323460a440d28ba52c46007a009cd711a76371c07481b1072e0a4466e8013085e372c5de80c480270e5c66e8dc9052206945d28707120a372c0098dbc81d334ec6b88dc7066a0e5c14880e9034a237c5d28dc92d3a2dc43768bf712a103a66e38291018a35c41be83352cee2254148870716e2372c4a887dd085d03160d28ba4814b103ca12864113c902061ce9431127a2354160859309ae1ce42878065101a24ec46588c9282e13bc3c28335067e3f54313841d1059008e3f68eb0803f007c55a81a507a1007e01183d1163a0de400f8b490b3602045a2833b11de2cb453387d9167604fc39b8a9b166502061e88141168e1fb40a08b47003e2d243d18b1d0736008c1e88081161a0cb42d68b3b014a2d4c5998c0d0dda0314a1e8ad2818b0cb415e82e50ae2090c4e940a582822d1c011801f169202045868b1d065a16b459d859b073604fc0bb819714220d2c421408182822d1c00f8b49163a008c4b5808116663ac471d8d3f06b20d5c5698b2916ea09640748835158a2b9c8d18ca52a2d02061e88141168e15f400f8b490046312441a91a32d124f0409f80db01022b4c05280c515ce34d40fa81fd2a2d031600f86511691029658e802317ea2b12040c9a70e32177c3ae84bd08c5007e58e802307a2167c0408b3b014a2d1450187eb198232fc3ab948b161a0d9419680c5003e2d1cad68b330af213649a894b10565007e1e887eb29160d5c6608ae70b3e15f40cd92130e3212c400f40a581022cec58e839b00460f4466e8b470fd2482400983f481030f4458e839b004602945a28cdd067624145f48b47161a2ccc3f486ef15a60314040951d165103165698b1d10da2b9a052c3d10046280c2f68b0c80472c740118b49028a2d143838b0d036203140528ac4818b008c5a48145168a1c1c586837d0362166c19f8a671a262cb439b813f276e0312052c4af0149008e58e802307a206c458e81fb0b3e05145a2857d0fd20e3c4ec92130e521c9c6718ae716662c3451983351676170c258801f10da2b4a00fc3d10fd2167c50386a1165221d400f41fb963a0f440d881fb0047008c5a341fb8afa259a0a2c1b107a2172c5a3814180462c72052c4c915cd008e2bb838b12d60e6c1df91c317ca224c44a85ff234646748eb94c91fb600cc0118b490b361f3ca3b9689278218ac36c867d00be0454052888e80470e6c1c58023077e22548eb8893234605042bb83d112d6051459d8595274e46ac0cb8b0d025a280c0ee8b44828b0e2c1df88950aee) (ReplayFast.packedGroup 6 0xba68a89163052244ca172c57907b505162ce814528590b8e1468b5a85ab2a7c88d42cfa1be4214188918c8597106432a42c988321962161c419074d0b0620c83e0857b1064202415b8856056a043c08702b50216042815a857712fc0ad42b38972056a158c42902b50aae213815a855310940ad42a78846056a14dc42102b50a6620f815a852710740ad42918836056a147c42d02b50a36329815a850f5ab4259422b84564532123c38d048d000610780008097168c02542858d86382a140c0e51401029609480a483cb16040f242518abe09420c3c63b030d09e61678ccc84c70184131424588720912136c5e70561099e0e7899e806b0d7c01a42658c1e12720dcc5a3037109560e7969881eb172c07a412d871604b2103c57714f9075e1ac82548353066419e41458af2167454d84d92dee191427f8bfd001a02e2078c0f1040d04a600181a906ca0d5c6608cbf0fd6075c2d18757028a0994133863725b21b3c90986870251099e00187eb07b909960018cbf0fd6168c3ab85471cca149c03c9341032a1e6a0a2c00303520d946608cbf0fd6168c3ab857914821364ae08144849b12b429e84a884834af426c860683af000c2d187570fd61e6c0ca81d70eae1fac120879b032a32fc31b81a906ae0d84aea8673072a27846608a030962172c266857b2b821184091959705a61dec106879b0cc61e5c96c855d0dda0bd49ac867b0d0e124c05b81770a5a48e442b80552d9a095c13295e10499012613380491f960c247fa404986160122126c0fd171e081c12682679f763fa2132c01f18d21664489424d84ca09347e8931f1fb10936744824d109a3ef47e586d324ed09967f5931f1ff909363048e89109a21443698907129a1a6c8bf424183520d5c1b08cc10fd61d5c15b879b04660bda11fd2130bca1f020acc4d90f4a4af40ac811a84771d4472a422ba0f214348bc42238c723062102c6430ac108065e99449092214ac22c869c83fb1474291848481930144a6f80c883f715e400141799f2a05e479f8f8483f320145008ab683d3214ca4c41d383f6049e093845102b5073e2be80f4837700b482993db08e63f720d1c1cf2d49067e201815a830f10e4a71402f805e2cea0bcc107020a3cda0a9c44f02a6056a0b8d5ff02b505be1eb815a82d3145c29d851482cf02c4643415f8afe15dc1c591d7235e29f40c68e410aae256a0adc15b1ac9057606096b682b704cc5cf814d944a007a099c1a5000504a63cb847d0f3504961d5805d021f578c010410b8a8e5c02081c59d0e8d03ee0bc8aa9156103ce1268a3881cf0fec48b83f8817b0ecca3040b9a3721864475906f08b20fea004c009003d02ce62491ed0f6d0136238804d034a043a026cd1b0e060dfc8e48afc80930c447de400781660dd2001c01f000e000c02480b88007002400380e704f21f9c026815b04da000c0d8839707820de44499527051e001414280f3017a0bbc1c891e30dda05bc4ea8123037603ec05b952504560abc14083e7054e08ec10284d11c0612e475f40fb8012001c0ad80e704f201340d887e700060e5ca938005017a0bbc8f186ed13aa06ec1bc816f02520e44079826d051e0a141e08899104a22548eb8893057a1ea40c682870a6a08ec14080cd019603ec78581a7076a265c1ba92b727d2036c9738787021642d4157821102d103ee00282ef23c61c4c3768391140a1ebc073827907a619fc2e386031216241c14d925b041a0adcaa3881f0bfa186c31087410dba223205ec0f301ce09e400480070fce09b402681b1051e0a140ad8003072e549c00283c1112a21ac8eb889310f60de415e87af07a6095c05f813305720ad41438187048208fc0948125017a096c4ea86fb0de21a5448187fb0ffa1cfc0f48314817b551c10682571f3209940d396cd05c6443c28880bd0bfa43b40fc8ecb216903ce07382790012001c3f3826d009a06c4147828502b6000c1cb9527000a0f0444a886b23ae0de43d787a90d1e1ee43df86ab08620ad405f83b3050e061c132823b02460b8ca988f9b1d9a4bd41ba824d12d1012602680090fce0f34073827902b60e5c0d882bd065a274c88b8049112a15dca9382850d1e5b3c002857f0205001e07382790446001c30d801f2826250c40980e704f2056c02689d30361001e111801f01e6001c1b1859b02b6039c13c804d2a9e057c0d8400781ce09e411183a302b6115c02681b1065a274ca938895000e475c15d8c49050903ce00f80f3054e036c072961506c503ce0798223003e01340ad80e704f206c41bc832d1c6903ce141849481cf069c07982a701ea06c400f815b06f20e644dd962d112a001c8eb91af18920a1407383cd0aee2f94a648fdb11b61eca073c0f5036203cc15380fb003e056c1bc89bb112a04cc17791d718920a140ae92b701b60eb4449886f069a21dcb16800701ce0ada099c379033d039eb5d800302b6007c0ae86ab23c6053437680e705d2024ca2f40f381f6169c07a81b10266186c0ae8cc5256e09b40798be9050a099c0b381a302fd059e07d80f503623314136815d256e03cc00f80b902b6169c0b48293112a475c4d0800702ce0ae2099c171051a0b5a07dc22301ea06c41c1815b073a571400f8457091a056c07d815d01ea06c41c1800918922684142800701da4d342bf81332d66074c55380bf0a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a7c11c920923de094494b82b684a3279c15b40d1a426090c266405985320694739816502fe4d6402c8171024e48e42de83270eda2ff400c82f305ea56540ff823928060d941b392f304a2034202cc2ef061a0164296430d8c1a18ec33742ef8b3a0bbc91c8857064e006490a8b3685df183429685290eca2cdc2a3823e85330a640b2859d02d614a42ab852d0eda1d94b8182ef1ce60c341219213047e0d641ab861906425a0c902430d82ca167417784cd0b850a660b2816b2e0639cc35b816502d614b43b2805705a216742e18e73099a0a641219214853305942ce85290ab6155c296876502fa00d4b8182c524360e6482f861306ae585cb4195f2850b05f4a2682fd06ae2464af9403789222f4c247949708b200dc27d4283872e150a0b4cfdf02d109161598112845f164c1ce919b28ad081689b83f51ef507be33b805524b107ae0038204831715ec99e40d98c6e19dc3399315247601040c540d385760012042c2fd16be4eb202dd01f0efe407202ac22d01a618441e3805b2146183c305860d0cd61754106805521ee44948b590c7007a4f4442686d301b24d141808f6d201a3ed41a6808522fd03661e3805b0c160154307866b046e0f4202ac0d300b60f1c308860f0c1a19ac11791ef2b821f54141805501b207ac14240d9a1c643a411b80d883d7083411b824506c6213418586332b75015611795c1050647bc3e580d30faa18441e3805b2146183c306866b0baa17d410693452dda2ff49ea83af0a12015415781ef03d6216c42e924511ae07140e3829921f2416c87d86330db20c443a641efa162432c82790cd0efe0c3480241eb83d607bc31990fb061241d2000cfef1fc240440009012845f18441e3805b2146183c306866b0baa17d4106822f268a0c045fe93d5075e0d0c861834d1fde403c4548fc2869b098c8b0434390b6491492d8257038e0714879829985be5b347d2422f878e183c335823707b5034e1e3805b0c1e19ac00480d3045e48e41d3912a81a7016c1e3866b0cd20834069428587ae08dc7a54245a1460ebc1a993d121c643a406cc2991ea5034e30890a30c1e18342ea85f52256433cb7e803d038e213436980d301b2570414193f522964d1410540d9932603648b780fd04c64052069c6d30c1a45c4305916d0c22428c0d585d50bea48dc8b7862f0cfa098c3fe90150db20c048b9914b275e19e202dc01f0c1e19ac02d83dd01a6134486c923907f1034e1ee805b068502163ea91ee80b719ac26885c10baa19ac12283010cd2034c91b84d10c1618349bf81ad099a1184308860f0bea083402d808508660ed47ab8f811ebe3d247b3867d007a4f4442688550da6152c453828527e9021611b8f8280b701fc04283b500b644f414c915a80b7016c2fa834d21ce426c88f93d1109a1b4c93b92cb227e0c0c33c434d80b606b414c915921e24284317867d27a2213442a86d30ffa229c0f7828587ca1bcc14242458cd219ac06992370c161834308860f0bea0834219824520421844307860d069a02148c380610c22442485593d105be4014426931f06061b4c33c826323150d367ab8f811f063d7c7a48263007a16da122d021048a3e047c18f7f1ebe3d2401e834c848b02148c390ab23060d348c040d3a212034c33584d10c1618349bf860f0cd20f84b7693d5048a283c904840d081f0c24841440d880a40840728b8f2abe2eaa202cb8d1abe587c69643e18cd60f84307840389a20fe67bd8e1507eb0a648aa43e18cd210ca069c66b01a64c1c3f182a52b810f7e93d8acb09250f763359398867b18cc19e43dba2423da414c914087a30f4489243d7a1720a6485e43d3a5e650921e8d14505323db20c5ca6d031657021e6c0050576007a000c77f00010f1e33583c38566007a1e0c73309ea17541dec2d7002e2ff2120c5cd04810a3e77e828f1e0d0eee7bb9161051e0ac4153917522624b7c8a743b187360ec21dcc7ed1d550ec61be83b086a70d4c8a38f6f0532449a1dacf7f22ae0a6489d43b1abda0742003c0070ac10ebe85196dd007a3d621a9c353223a0a9c7ae435385620d4a145c28b1a0d0b5e2eb83f108bd069e8bd828f22cd03fe0d380fe839f1d7c0b28e64834f151c2bc81cf034d03fe07f820ba26e459c1588f7a839f197416b40578a8e05942a280030a561d7c2bd8579041614a416881cf0b7a0ebc0938b3702ca0b1491c95f314c20d5c1198056875f000c0b282ee875b054c2e08f7b22aa0aa48bd43a79ee60a648a543a38dbe21e21cfd1bb1c8254d43e94399a0de4f9a1c7d40702b90e1e45d815c870b2b848b24383a03e3f14286900087030b7481a437b940e00121bccb55180a2fbc5ff838b24650dd680590010536405a1b6c0e516b50da6b7b965119f90d8e894914905323dc21a9cf6505223dba19cc6ef0d6e486c1c6837a82cf15e426c942d02ce1582145c28b06721ce46ae434d835618bc131867d10b62184715939e86971f5478743498b3a3f721a2c10b09f50cf64a6831126250ce63a0828a86270c4c8a84325a7464de40809216821f0eac087431f89ce090a18bd28919fd0c56307925882970f9c3d3814b023613f422c80951a8d0c4e47e9184861f2acc6ab8ba0830706140c189d085ff070415c42fb808a039a177c5471cca501427d410d8182039425a810d1042208c8d191d70379) (ReplayFast.packedGroup 6 0x3a2a1ccc43902f6054a077c37100aa004c50e40b38926084c099868f06e213542ab85590ab6136426f8bab016603bc004839907ba1aac2504399972e2f045d5856f180224c4466958f09da02dc091843107aa4f6c1cc82fd028613ba059c13309b22eac24982130d1e0dc424a846517860f745cb847d070e02cc5d3438781820e1a059c57109da26e40598be502462de44888b8888fb2adc55c84ed01660a0c0918aab12222ab21c3ccef2b1e20ec1c38ab888cb1acc1ee8bc281df042c26f84d90aae084c099868f01de146c2038e5d04864b042328413086e04bc218864f17891196085821309be090c3f884d91cba4b0428d851d0ab615642a381330d1e0dc40bf8123093a04bc3058d8d00e60ad2077c4e109be042c2498213026611f4224815309120fac077816302ca147c71784650d56397472587f1037306e407e446589b22eac085855708ca0f74250cabb173a2dac384898488cb1fc44a992910d0a599c98380b481df11f409984d91756042c26f82130d1e05fc23281231cba090c3f8893f093a03bca2a8ab8893b13b45e240ef8ae251545cd80ef107a2da223ec4d90216156c2ac85570926084c099817d02f6027c296847d113e111c30a8bc307ba1f5c49f818910ea0c9434282fd01e5125652f8eed05ea0d0a249c133172e007c249839d042604cc1b88bc105ea0d0c3dc8bbf1aae0df40028a810d562e2c5b28009107a597c2b88baa89270e743e582130d1e0dc43d787f10686158c5f2421382660dc40cd82131782084c00f837103360cc65128d948427007c347833104262f647204213866204a43478d970736084a198c12902662f0c0998b970d1e0e74109c57717c907d60fa8d5f067634ba0fac331065a36620aac4d90865041e0aa81f5020a041c79c8f3304263cd2246c153024e1e9c1b8846507d6102412192950f3d11f630580e088e30dc4a89446d82a6049c30a89b505e60dc43d484771aaa1224232840907d6157401394e90d0a02d4ac680fc88cb214cb3c446380aa004c40a445f8c8a497c09744578162448488d829b225902c6058914105264572058c29105564532001c0b1000503fe07f800281a7034c0014037806e000a0c5c18b0005038e071800281b303640014451a42a000a227d37f00050ee61dc800285f70bec001444dae06000a1a2c34500050c96192800286730ce40014317862e000a21cc4fb00050b96172800288674dec00143498692000a1b4c369000505160a280028863485c001442fa6f2000a216ccfd0005070e0e180028217042c00140e781ce000a138c2710005040e0818002814b029400140238046000a215d44b000510a651f800283cf079c0014195832a000a0cdc19b000505ce0b980028107020c00144279c2a000a212ce230005108e4f78002884329b4001441f8fba000a20eca730005106e67f800288332a6c0014415a7e6000a206c99300050fe643e800287eb280c00143e59482000a1f0ca0f00050f76419800287af5bdc00143d1a586000a1e3cd0100050ed6a1e8002875f4a2400143ada54a000a1d3d2a700050dce911800286e3167400143678b3e000a1b1c7e900050d7e2d0800286b3131c00143538fda000a1a6c7eb00050d0e2e1800286431704001431f8b7e000a188c5bd00050c362dd800285f316e400142f58afa000a179c57b00050bbe00185c101a502f605e8002845f1ce411742e18baa0ff2112c2251b0101f603e8b2280d301a493d42d780de4dda0b8c44d02e107b630581ec856727cc6db8e2685330eb4001428f9c7a000a0b3c0030b3a059a02ac67700aa19ba142c0410c1a1e5a12cd09f094d05a60a48741033e05a49d341ff8f5221d40ac407580ea2b2a039c20300e64bca058c0b10152488a0d2c2b3176505ae3d6837106e60d7c4c182f881ff138427d405798d2007a026cd5700090066960831e8013000c00485c100ad002600c805709a2015c004816515365c0c507876d24722ff41828017009a11cc02e8348809b283cb7b82590b3a01740ff401980ae00242738e7302ca134400c828502fa05ac296876d099a004c8c39041221245ec170878301fe013200cc05702ca00640d283ad07f2094610f95d2834b48e43be8bfc8033015c0048e7302ca0034a5f8019034a034c1d68d01247229820d2d5d307f248e4009832681ff090c9bf40d39ef638540ad917a80af059406980030b3a21f408183450b861db4a02857b00ae2ff407f800d0032039c09340d39ce60594069852d034a004c0a941a582ca034c29680091ce60a140be801307864a3c8b190f320660b8468a40d382ca05ac0b29239064e48e43b68bfd01a606920ffcfc907f60b5c27a41a59ce61dac00185bf024e1db400484e702ca1fc40d283911d35069615c82b5047207fc94f40d39ce6004e33b805523e500260b2800900ba000c2ce85c100262a6ca16876d280a2ff400693d70173049c05c80d1851e3882009c165002614b491c83268027002406887bd000617043b693d701a650145fe8127001a004a069c009000603443b693d70f7a1ee42e081a502ca13ec0a9855700b2560c0df80d517f6224401f80a1055e007c0698cec837f007400240d1801239cc35b894b0fe1016602280128013002473981650b3a0a6402c857910fa4af4a1687650eda286c91c817f027206fc068872d1a22)) (q (ReplayFast.packedGroup 6 0xfe40fd81330002102440e8185008e049c93a83ed0332051c0b392f3015a007c0bc800501823ebc7048e1d177d011e0c2864503f64f0c1f0884f0f4e0b9c2fe4019800e0fe426c800107ae10cc30c801907de011c9e183e5089a18e40b28e2f028e5b1a023c4d9086600641cc8437133a0f5c26c84330c3200641cc84070332102421b83ef000e04cc1b8841902ca38bc0c2906f08ba2b2c05685fd0aba1c5c371801f07f21fc426c81fb06e205e402391b5040607ac14f8377072609cc11c940316ba06c41bc954d03ea107c44a4047a46a011c0fc8405063612d4002404798d23f0200cc4d908660f5c003837100ba03bc17d82e507320344007800d093241ba003c4d906e2001cb3883d70866017407783f302b20e6432293450171001e1fc84d903f60dc40be8177027204c495e80072cbe0f9c0a5884f024d001e0bb844d06e24af4322813702fa0fe426c80010012017407780b901a248e4180812706920fc422c855d03fe47c43f8841d06ae0d6c7fc82ad1d0100061b88213037a001c00084d92cbe5bfc1eb805d01de12140be80d08003007c0248047037a0004352869f0d560f743d3837105e60d0c02982130266039402780e110a61994ace80190ee2137c1438409023614ac42191a316da1cdc8eb8893284e0a5c657404f80a616640728049008e06f400083dd000e084c099813f02c6059402c805b009e0ec46c9405b82f601240de80010d4a147c20b849480b31a7c35587a705e60dc45658bcf00e2158426f86650571012602381bd00021aac1ee800700a6084c099800908c6004c9ea813f02f6012400f80e50786013c1ed8bcf288d012600f83510b320ec40d280bf18b9011e1b881bd05e60d0c00087bf008e025c02c8457008e001c1b881bd05e60d0c00087bf012e01640bd800900a6084c099806f268a501491c805b025e10c493d8d59147a012204bc04700021e9c0de8153024e0344a2381fd043d011e00087a7037a011cb3c8153024e1234121840907d64a540fe4047837a000435588f68003011c0de80010d52182c30a812702fa05ec2ea93452b3a0ae2023c1bd00021aa400386170c161854093817d05fa25741098053088e0ba4008c70323923982000c1bd06e20bcc1a182130fe2011c0c48001012e0334008930d0a5a10c40bd83eb062a054a008c1bd001a004400786a3042619045fe86cf13a20fac15781d2812f06f41b882f3068606243d48007012e26d426f84e30275025e0de837105e60d0c0c487a902664c34293852d1aaa137c0dc8e2e800306f41b882f30686084c3f8804703121ea40038133017a599c07e836104961bac72e805b1aaa00047258e2f0175016e0de83710aae11dc9868e8b0c76049a000c047037a03341b882f30686084c3f88189000e599c1b086eb1cba0d9409980bd01fa1ea402985090ac210c41f58051043e011428e81530c7a000402783bb04d2128c8a0404f80b63fc2000c281078600048514047812e0dc40de82f30686084c3f887a907261abc8fb8685016a05b40e6804f0232011c92e41cd837a0dc4179834304261fc4414839302662f3c0b687d7039a0ae415a8099055a05fc1168525073105b605e82b4816b0dc40de82f30686084c3f887a908b235544148685072607640e683b30569025e1b881bd05e60d0c10987f10f52001c02981330d1e1ad44a5826d03aa076404b8017037205b48fb8325016a036c07e82030a3e07b40be809f079d07b60bf812303d902d6357868523ee156c2ab80b525260ad41b881bd05e60d0c10987f10f5201cc8da82ad11e6111a192c21300aa2ff4a2384568373005c72e81b91c95025e0de800703aa0dc4179834304261fc413686b51c5e009c04b8e5d031202ea04bc1bd000e075435a80271c5e0dc4179834304261fc43d481d90aae09b44a5805302661a3c0678431288e58744e8840902fe11b40918223012e036c0f6c1ed09da0cc20f6c4ed16962c8458885991bed025e04b82b483b306f41b8813b823604ea0eac1352c52577c17e86af08b20c9209dc21306e238bc0138529081211940779447024d046e179818523c9001e1b881bd05e60d0c10986130f721fc43d4811b25821adc95a872b0d6a0e3426f847102ee058c17b81d51c96009c94a9307000d046e1b881bd05e60d0c10987b90fe21ea430984d902b21d9c94d86b5082204ec08d80ef0eee02e20dec005003e014c347812b82ba22dc45e91a3107e06f2059c005096a007a029c01f00a6124c099868f01662e745d4838f2c4d02ce02981330d1e0f745cb83870009014e0998b9708fa124c10981330d1e014c55b8abb07ba2ae446084ed175604ac1418aab12962ab2029c47d05e602cc1098371093a182c250849503da101c20492df27060cec29580530ac210c41b2836f23f623cc612827d055a41844da882b1b19014e0bb845b08f638bc029957103b10cee109849d016611f430584a1092a4b7c20481ed05e6124c099868f06e2105c0bf84a50ac2116c22c847b15962db443a8179170a0cec5e344a59d26497224ac2f306e2149c22486f508ee12241f58199092a1582250c37102f6104c294449d88fa02cc249813317860e643d48407093a05ec04f84711cba0ae224ec371024e12241f58485092b01c4706447d86e202cc109805d01de0e6423280d1090a049a232c371280a) (q (ReplayFast.packedGroup 6 0x1a6034817b00b600d4008807101660c9c80388bf1ab101c61b8834300e218fc3ea86cb23e21eb4942830525e6014a038c3710aae1524a4b86870a520d2c1a1405b800205ec179842f091e157ca4b807100b501a6000817b025201a4179842f015e1d6ca4b406980d2000453b81be80d304a401a8001007a00440bd8133001e07a4365845d085e02ac002801d00d2402c23390188157000421781290da247bc09980db13f2001400f836d27421a0423389c681333f8c7f88fb72016406480b803b08ce18a410b85fa806b4d8c01a4053801224fcb6a9387088d00d60bd801117ba00240c1803d02fa026421e86490876000401a875f0346073c3cc9497091606c4002822700a6119c81d910105ba429a01ac17b00222f740048099087600043248e331052060c0be8371006a3a2c732810307924edc26187f10f92089c0d88005003e12d4029d0a320660b74879403582fa05ec0088bdd01ee00244e88099087600045188649087a05543b2855d00a61e9c01680350d6e187a029c17b00222f7418c80990a36002421d800102fa03dc4e88e33049e0eac414818306e2046c05580530a9202b41a140b581f624b412e40ad85fe1fc2055c0a9037d02660bd801117ba05f407b800913a2060c296843926be0c7418c85570ab20a740294097822a017e95c82bc80a74c044fc403d802205ec0be850921ca418c817811500be025c5ee8009007a446c029806522620544316882f115e0af2029c097002246f4029403d812e07dc01e409782f60044872805f02fa40bc83181150a1242ec0318151106220bc42f88af033a104c83180630a1214b488d8635057a06d202fd06306060c245ee90ba807b3b740be902f02f6418c8728edb0022142401e831108760024a3a8059241e426497990bb041e4c5c89a403d80a605ec8318ffb00be4394008817d0002448404b803d1f3d025e898912f00de3b7481790631db6142401f8017273a028489685f70c46025c89a8099129e42ea04cd20f063a0c6496340978f020264527405382f6418c7fd805f02fa40bc8728edb00221424029803f084e0004897805b00de4e74050912d0bee025c03891350f02293c3128099906223fc1654097863e44da038c51b0c820dc41a194b12651016e000803f002205ec2968439068a130c3ea8bfb0142111c3c8938680a73e7c01e84272241012610b94da807b041400f4017819e0354056842e801f003c00b80a0802305ec0be809f00921184008805b0642014c296820d00e2013c11a878f1b46461c21386052156410c01e81c710aa229c21f904080e3118c027c427009e4552029c0930132027c008805b00a6009c0248321096205f40aa82f3001205ec099807f13ea104ca028bfd08ca1e6c21085e10baa01c411f8a0709060cac00f82b5131e036c08888211046468c8eb8287175654445b3408f817e316a038cbfd0bbe175403886af1c960abc07e4071882650143cd8bfd24be117c4fa8421247212c4179807f07be585c72580b7011e0bf44ae807103a222644128113003d01c638182cf1a59004604f8093013205ec008940517fa106417040118126026404f807100a601241b889550376531c19082f302f605f4099844d04ca46e43e080111c96196c07e40118f3a0bf44ae91870022050a038c09312aa0124179809f001202640bd817d026601fc1b8800106860174038844d0a5a10e407f83fd27b646e45e9802705fa02dc05580cb012e19e40cd895d016a07441d040b5803e22644128244812f0f743eb80f280e3027c02e809312aa02640bd817d17fa0514170405b8002012404f817b06e2130c232852880a705ec02940598aae1192029c4e108ca03fa027c29322f50126024809f0999012600f817d013e02640738155000a08dc04f80930092118403d934108ad012604f82bb08c2000402481df01823e8a024c09f0576118403d820d0462428c89080492472115a024c46122c20074861900b01aa098c12b8936808f18ec02a4019808e59d402380190d6a001c0008371009e014c31c86d52d8e004c971877104aa0122029c04f0266011c00c86b5000e00041b8852d0a4e4c3409f817b02c6042c26f80590f86042c96787f104aa1ef42ad805b076e0adc36880fd038255040eb866514a2130c029405b8f860abc33b87bb03a6016c1b082a105ee091c72593de80b709540e082ad05da49ec5414059a59e1fc412a87bd056a0ae4119846b05ee0d8400f80590d72016c0388b97177e2e2c5e1837d066a38d2038d2ab125a365a02dcb652556320202cc68d00b219941e140598d1a0ab43328bcf2ba60f6a029c3cd07b5013e023800700020dc41ee804f0a5a149c0bd84df0e560bf402982330ced014e1b8852708924f7c6ea8bd2809f0f743d486b50c72004c338959d0093027c0b1844906e2147c59b82fd27be046c80140478032001c09a800106e205f40bb8439068a14b42a385570ab6137c31c92850ee2118c224860f028e06a41ff8b6d2a825b345e94019800e00041b8800902ca24fc16882c5087214b42a385570ab600640be81350892183c0d483ff04020384a8b92e50da24f3200cc2d102ca59d4ace8670800f13640fd8371000e00640be8177026e4af42268645008e017407780d101724bcc09383bd04e1011e00c8177089a0dc495e8645026e04c409c817d000e) (ReplayFast.packedGroup 6 0x442ea86390c7e191c1fe813300665744805801f00ae0db44f3868105720e2441c403382fa0bcc09985df0baa00cc8d6806501fa4cf48b382af06a61aba019c09302660e1402285d507fa177c019848900721374068842c8073009c72592af0d5e0d6c0114033a016024c81983850c8e18fc03f915f003e015c4f382af046250cc0c090a318f62644130825b04be06c41ca811305ba0b644118ebf10c900464a8838502fa004406a8032802301149ed91b905fa0042019c07b05e6106c4a883850ef20c0c0be8033206604cc02283f1101203b42ae966501b627f4725809300da4c549d088f50d0200e206dc95106060e14a70820d0462428c01cc03901a31e348b3403980721dec2c2403380f60bcc4a8838508360114a2384890c2a48f406880d504861de42ae803301da1a14957802701260ae2019c303206601ec2448fa300660114a2382f302661dec07e91e1041a545c162827f2146036c279858481b70e14234916681ab136c36f842c81a30bcc4fe8e5d0e1e32c203dc04500f6414c1fd8bf90e3e05f41e68011a14606c40088c1c819f0bbc09340bf86e2090205dd67f240e072205cc371068502d615c89ed056d02be8fa8368815b0c848c0404186e208ec22c949700821572053c0a7015e1914a1280ad17fa003407340af85e611cc1e940ad87823f22033c0671f4502ae8b38f7b054e4552051c34914f502664868420812f16640cf923f032501c67bd917b02b644da035c2f5242501a6005935480cf3e8414d8faa80cb04ccb324063801e04cc8d6406180a6005c1e8823709f1005e029801700a6254411b867702f61e441e1838480a70f6c0298f5b05223d8a02fc06b02ea028202cc17b1201014e1ed82a70562446a01ec3711c5e147c08d4035925a31f200ec061263d00461ec8380801705f40bd8011002e00ec226852d087203fc2ac855b09be007401a800b007a11044e880010092427485f896520622f749af831d00720c0cb6a824f06820d548a84049a7464f7c065818a807b002c00e801702f6004401d800917ba42fa005c035003a005c0bd801100761134132804502fa04cc0059029007a57449ed91b905fa41448688fe3211204540d5803905ba494c10e8855157a03745a8403d8a1205f40bd8017002200ec2268265003a00d4005902908820004869905121a217dc0328627007a0af445888ff05960cdc164400b806a05ec0088017007610e426f855b0ab214b4226826501fe01140be8509142a01b45ee935f063a028401383032daa093c051835505fa012483c9039214a019408a800a80930124813903f043a0b7c1e240498c4e00f4824907f00720d0201ec065012d00d600e801702f6004401d844d04ca05f42848035216640b482e90eb21fe2f7408a80650c4e0c0c02f400ba5f606ac01c800a806b00740bd801100122f74859401d8022005c01d817b02fa007401a90ea807701140378437014100d602283710a1200d4050877700de09948dc9069206245349599150806b10dc4b290690bf240c200ec017008a00440bd817d0a1210040338635089a099400e905d20f2085c01a8441057a0004458907b11fe17dc1644035a0f24174200844d00124f6c8dc829b19e60bf483985e306421e7200ec01702f6100422682650c6a019c0f08045002205f40998509003a0c2401a82bd001257449ed803b29b6012410790a4807727c44438fb6806b0c240f088af116620bc430815103e204544f8401d802e05ec200844d01fe18d403381ad002205f4284902d022a007415e89d11166028c403803300723e5c6d29090803b099487f829b21e60c84884401782f600f401a80170642007402c80710076014c14990830612277c87f4053807605ec01a801d00b201c400b8063061239e473b805320d1018e01d817b006a007402c8071002e3b0c760805321d500ee02c801d002e0c8401e817b02fa142421d80ff13a2028c01d9069061243aa01dc1ad00ce18d415e88ad081e40b482e803b022a1ffa02cc017064200d486c40538622014a00ec017064200d486c8017064205ec00e908280a70164979401d835a005c190803d02fa00440bd81330a12018c02980092082045400e81511062217c02d91e100d2037c0758aac80d33fc4982901680b719dc0da82850bb9014e03181ad002e00f40bd817d0a1210ec22280ff13a2028c00e902d206240e431a82bd258a4c1200ec03b1bd9005e01a803d02f605f409985090002014c034801722be430c8199073117e016c30080632cca0074056401780d2026c0298001006a00f40bd817d026614240558017013240f483e917d00c6180423380ad8076045498482c0802f40a486990d50076180423382c1114a241c46392ff0586095c00b848f016a3e42055c06900a6000401a803d02fa01fc055902921a6435401d860108ce19f416088a5120e231c97f86950586126c8c940ab80a605ec04c9103061241f204cc03500a6000401e817d0266126c04c9665091e06fa04cc26908260262038d5a506120c2c840406980a600d401e817d002205ec099850923c2016c155829100d2126c8ba8413229d01a680b84132001016e8619161206641cc45f900b00c618bc08a828903e60542029c01102f60dc402d84130c6e14b41a280530faa1e443b8405b80b6000401e8069063e459c8c084670009)))) (q (q (ReplayFast.packedGroup 6 0x1b431e939b000619dc339926b050a0c8400b40038076003c01f88e502660834036939b0c7a05f41ac809b00060ae472e8e4b09860e92001c003235900fe01d800f0072083401f820d06b2018c106835901b203dc15b800b12a204cc05a83ab00be258c4808321041e045a01fc041007e18e40228443002219da022c13305720adc005895102fa011413e827b0862116c8d6817b13ce0e0c1938385120203ac17b810500f5011609982b9056e05f4261848f2cca032c030817b13ce04844e8403f82660ae401f82b70aba397430780e307a2123cb328061016a395c8da4041857200fc12b82b70016254423080d9054a18dc13782211cae197c36583d11f9a1f540bd82d50626240416f80ba807f175c2ef845913fa1a8c4948221085d00ee007803b007200fc020804f1cae08340228041031d013e029860f041a4c0c0c74041807200ec147800f007e083402087bb00a6183c106930304460adc15c80bd0fe21e9c8f180ed01fe0064087847912a2013c4b1828b1ef2084486b404f841a0ae415b80bd0fe2478c07f80cb0d560bcc09991df016a0d94186811c8083003c106803b1cae0104022c2b705720a7c4fe4041801e00e401f80530c1e00ec33081991cae083411183eb051e04cc70982b7057227f402182a328824b1c068811f1386139201dc00f007200fc029860f041a00ea01fc00f007e01144a8820d06b2010433b4045801e0d6401f850900b500fe10683590c1e00ee339863d0429003e01c800f0076054c2408170807705ec0058951001e00fc01c820d0266599401d806d01420d64223865f07d2122402289010c8e4d7c49c855d23f24f32022c06d0016254401c820d043a08ac15c91f90c8e3812007c00f007700ec0f1821d26b500ee0f190a5041e4342007c00f00720d6422383e90076002c4a8820d056e0ae414e80430cbe191c022821d00b10116005895102f608aa007c01f041a00e401d800f001604cc8d6804f08ae019c1ba865f008a04149b6864c809f0c840d98321041a00ec03693a5009d012e0728b968077054c1ac829880730bcc106805506b200e4025813301de1904324806f007612440748075016900ee02a83590072083402580c9019a00ec07786490216102c1f592f7080e04cc1f3801f020e499c2728101090903be02a80cd07d2012c1ac804300dd033610680550096032401c835906e60eb42a8845b019a1904322812703860adc15c817d017a1aac13d93670fe21e646bc82f7058e2742066c055009608340648359024e002cab940c98c7610d41b983ad08b2395c9c1404b809601be10682b8809700e402a835905e6083406680cb019201bc31d8e5d098616d41e88e570aba038c0779325241e012c3f840ef88260852046c2b7076602d2037c0c90196033402a8359041a03bc037802702fa002c099932505ae112c05a827d06c2130c04640ef819203bc02a410b856621cc4f482111d590406186801a8193083401d803900aa10d41798359019a032c1f4847900fb01f4992940280fb0dc4b3c840903322e42021c2f30aba39744d24039841a015401c835905e618ec21a86110aba11642da8101086100e602a820d007201bc21b8043001648a42ea810303b500e6016805506b20bcc106812701920f9c1f483eb10724e8c70b93a128e60e341358bd3267a51242488e5108a615743208645080e102c4a89003139a27dc1ca82b71346472c05e82a1255a04fc08581e70072044403e8aae807300e408881130b2a0f2ca9e87e50449044e5c38749173904461be83bf112622548d1919d2a7a50ac178410b841a0adc05e8951003e04260bc8b5d2a7a468c44980390fde08f201cc0391f61040e13b82750759033e2ae89fd03b50156106805528ea033a02ac0550212002c067c10300aa033a084d23926aa500a02ac1032dda18ec084804100a90426081820d29d6005c0234103841a4bac10681090c82040c088810b0c3a4f6c9d0880882234d5c1b8820d007648e40858e1703750426085810908e6083401683c70c3a014441c81db13fa1574322811106e20d243d292f6822329ec1069239056e02d44f3836505f2083423984f520de54fa084c20d05e60424085861d00a220e40ed93db27422a3c4048bd3289219141a1943b056e02f43f8410b841a00ec91c94028213083401d92391d06500a081c6151369014e224805281df0d64093403d81de04dc1b8803c81ff1fc497787bd2a4903ee1be87ef28ba2f0a07bc4450b9903ce00981ef084103c62ec967a81df0dc40aa83f3007b00f40ac40d381822ea202dc32101a65bb41024041841a002c020820d05de1e4c02d93d504090106190889a802f10bc1e880170c765bb49ea804081db038c43191e280670bd41b18033242503ae7d888ab1f41035606a80f081cf18641d793bb1d064e84248938a81ab035410d40e18aee0e2c3d085950e720ea424f94092dca509c49d894123ae13a4424812d032d037e1be955881bb07ec10340db810e0a347ba40d782a605ec11583850536455206ac0d709a50346186848681272fec8e3407b957e2c0c560832f15e101a61c580e50ade1e841d496ad2342275c42186bf0d76475c8d784e90f661bcc1cf406580ca0cfc1998b0e80cb2c7c19b8b0280733a1408281091e8500ce1ab8414802301a41e1817b0016254403d8045070a) (ReplayFast.packedGroup 6 0x1260078041801a105c03c93410841003e0078298804f009c72580a90315003601a81c30019008e01a82f300460ee438d804106a6066c1ae869f0f3a11d402486390351017e53d914080b756a41cf40598c76117a01bc2f3006d01561fa833880a30d64460404f83960212024c3532da1011617a89b080830d4c9ca403b83f613f201ac04106fa00ec01a837112a20d7c1b38bbf008708bc5e1404186be00d45cb403b803e00d41b8895106be0d9c5e18b9700762f040208e19171501061af8035172e0d9c5e1839d00762f042bb883d16ca2a745b785550aa615142a791cb036256b45d58207106d00ee1b8835f006a2e5c1b38bc312a20d4c07a81b107c62e2c0208c49134200ec5d54041806a0d7c5cb836723ae010a01fc4d70342370a01ac03f06ce00d40a7837112a20d7c02b95512346224c8d080fb028100fe01a803f06be0d9c0a785870436296a01fc3671b2d00d61b88367006a254400f80df1b2d00d600f837112a20ea41af85450a9e00d402595672b46509c4218d930e6e00fc6bd820704a65b446ca403f8752559c42191d706e225441af804b2b46364c03495110082365201ac03f061a00d2021c89501f500fe01f837112a20ea40729567125a568c8d188932bfa161c2a2854f1c0e31fc6f0943b182e0abc06381b0807f0dc44a8951907521e8c2c384d701160394ab3892d2342509c421884b0d7e1d0c8eb94fb0086381c6ad8c7f189200fa021d1af06fe15bc71b869909d21bfc15f403f805a06c201ac37112a200fc01a8bf328b500d61b88951075215c441e804113320dec01a404181ea06040d883b50dda25fa01fc37112a2153c1be803f0362079407a822f1bbd00fe1b88951075223bc0268371140e00d44968180807734fc0024031a74e05244238845257e203c46a853f049a146435c8737084100be8ae832122f500b60b5810e8057000c0024029a33a0e742cb87d1035e2ec2007c321001d005e1ac8016803b2e2c1fa8bc280230df4008400d801a003e0059355001e2542006c00d0156082c01781a71ef5003602e9083001a01c478b8f7b22f60aa48aa801d23121334239847f090248e40568fb321b208644a6885b10be491419481c5011242ac81080a3078d00767bd82a922aa3c5c02e80a6801b0034200820527b2420c00e8951005a462400986390b9a1e3c6d1877b230e00a41068f7b1f6600ac8028309060d00762268250801b00740068b5722a900768aa96ed2106011c01d877b278e408431d850906e200c4306878f0ce644248c4852b257a0834270923921b2007431982d3256204f482040318a12011c8c3803f231206d46d1820d060e3dec89b8031008e1dec1849005030e42aa01fd187008e1dec36c923921b20cf40c3818e80774dbcae9847327b201749e396ed069239a400f403986ce29a2017c8572dda00341fc95d2805b1434841402185ea18e42f986cf074d006e3d3834f07ee113c23986e10c32158483785d2802f005c00185d9041a074c1f580f102a60bcc15c801b07ba478c50380ff08f2032c03e401b8006176410681d307d603c40a982f3004202e4992801a80430bcc10682b7000603c40a987ab0bb21fc41869403264a537c14f8072802f000c2ec820d03a60fac2f385e1274620e415b9473274209ac1339449002e46d40e140178bb20bcc08193a11d0609cc41c84910abe560200ac3671b1d00461c58d94800700e4001801106b20054223805302064fe200ac01106b2000c0168039041a1874028883927460e3400a824b0042010c00b8153001605f404a818313ee54fc53f8973005e043c3b98e5901ce15440e1402f841a4e8c41c838d14fe00b48e282a3052a192a00bc01106b2000c30e820d2746008402180151072014401684430c7218f4017810f058a0c8c9a98365002d00be001861d041a4e8c008801500420d64021863d0c6e02d401c801106b20bcc09980030c3a08349d180150042010c41c8661003200ec4a886390c6e110c1ca83b71d0651241a191b523c64f8c0bf813f0212019401790ef21f6125c888403b8c7a18dc0204021800608346d2401786b22a4436880cf0dea18f4193815702c2392a00ac01107ce000c10693a310720d64099803901fa00540a98017009203e46ea824905e612442af82a105d647d200bc003041a3a0a00ac2f300220d640998003041a0254b328acb1d061242008c003005a00e41068011281a005441c93a30266499c07e802105324f6c41c81330272503433b8a09015e05fa00ac03b00a500460018039041a005c008805308ae19dc9fc80150412272a008c017000600e4106861d00a220e49ed93a3151e00fc00883170cee0a6448c804113020ada020c20d01190046106883927460e349ed813900a21fc46b7801102fe0d841b581530452036405a403fa7b6083441c93a3151e0bcc099802d06860fe41b394f912a219dc1ba80d70e6e1dcc08780d5003d005e001802d0072083400b861d00a220e49ed93a308e604e41c6832105f2010402280cf007e24640bd804f060a41bca26403f807e0a62027c00b1232172433b96c8808b04cc10680d90da20a64092800b1232017c4a893811202045c10b822a80830adc4c0840c807f036433b80bf13fa026435e40178072005c01dc3210805005e00589510642003e0cf915480070834007803b007e)) (q (ReplayFast.packedGroup 6 0x1c5d58019073a006c00080230009000602b800300320e7400a8951000e2eac000800f002e1cdc00d80b717a6062c247802b07d638ba00dc37d0ae213da00cc057001a000c007801512a22e7407d8007000222545d591d7235e3124b09941b170a02dc00f8bc904aa00dc5e9848f0f4e00d200ac00d002e1ce400a401780062e5c00b800317861cd407d4017873a00560018bc28027015c006800317862e5c00383dd17562f0414195ad1716252c0d8400f8266015c0078013008e0f0c00a83e512a2067c8a0401580ae003c02380130786022c0bd8057001e0f0c02380532ba658c45e78072801f000c099800f079a005403b8b97000a018c011857510763e8c45d8093016201ea00ac003001e0f340998bab000a008c0b781b6801f015c006800302660bcc00d800f17562e5c1be8571002a1fc45e1839d00d22d948f186ed010225440048a811715005600680030266003c5d58b9700ba0f745e0945505061bdcad6801182462e2c02681b100aa2d92007c057000604cc02e803d12a22e5c1be800f07ba2f040af889513762dbc1e18003001a04cc1ee8bc1005e0b8c15790f316ca1e0c026400f801a000c0218b96801722548eb80628007053402b800f00062544008800b010a0d6400b8001000e300c6bd8571003a00b4624801518b606c405b86b5075a02740278019004d00760068835107e468c49a80652836365c1b18d94802b00a401694c918b636541ee82af1b2e05048d04011800a008c0208061007e1a3c35c801500de0ddc0358010802b0e541d4801d1b2d000e02b800f0a12000c00a80050046018435c803f0096365c00e8039081a10841ca967300420044037404b801a003c00a800500821a3c1d480e100f2365422881b0807f02cc0148191011e224403e401580ae00340148085011a568c6cb83631b2a01446bd83a114661bdca2a8d2b009a048c02a8c5a800700340148015000a02141ac80032b4634ac6cb8193146628ec1b188431af6135406e8d94802b00a42cc8575004601b441d8847031a0d1c025400380ae003428480290b320054992803f0006568c6018d97013e0d8c09387631b2a019c00280511af601649f386f7265a407201fc0290b32021400d800505ea019c6ca4003801a142400a932500521664ad18d9706c6365403380050ec6000a00ac15305b6111c03f809f012a05f40c180871806001453f800307ce0eac3d58279059a23dc4f191c50741003e1e1803f12a2067c02d8d2b002a01c4007805e802b015c006804703de004c00a91530e72365a007c03f00e229ec0074071878600a4044405b82d2003201fc05700ba01c4266803f007a35ea01fc00b001234ac02d884323ae0f0c0148191007e316c04182af01fa022604790208107015c0068c030cee0222038c057001234ac02d884323ae0f0c0148191000e35ec005803f1ed2402c62d808301fa0abc601401980ae587420483a30032054a030c0290b3201c40308347118a212c025408f8642402a03ec3211f4501de02b800680ab0e344ff944d021e015403b40578ef60036099800c806300c4a03807c807715d401187a100ae20d441d883f111622ec49a84d508de46ec1ea86ed00750126190835905e6006c0798048811b1ea43d387f081170e142968950806b0fac01a8e2e803f034c00f4035806a046a044c0db003d021e086801e810b00d40e14083810e007a03ec15d003d01ee0ee801e80f3361400f4077806a01da03ac0c3003d01ceb47801e804b009400f40719c4a007a037c9d7003d01b65f8801e80d320f400f4065ad5a007a031d627003d0186255801e80b7596c00f4057ab52007a026d5d9003d012eab3801e807f544400f4031a77e007a016d493003d00ae01a852a8053039400f40238182007a00ec0350fc5006e01a8342801b00c4025801f029a0074026801f001a05345b2801d2ca622548eb953500362f0200ec39d072e007200dc01f001a05345b2801b00462f0c9cb8baa801b007c014839b009a00a40158321001a04fc1cd80c4805700ac00f82f308360192015c01f07360132014c029178604a44a883f5069a00ac006842502f63254052819f05324024142817300ad00ae00f83f517160e5c0264029806a007c1be87a3073a165c014802b178203d40cd8429072201ac041842b0362001418784cd0d42030401f806912a100ae3d78a9d16de00ac01681b0805715dc1ce942301221cdcb5095be8053007c1ce825706a62f0454e8b6f005a06c4ad68bab00522e2c15785e91aae00ac5ad4029803e0e74a1180910aee1e8c4e9832d1b521d144499527128e17fc014402d978200b45c589fb28262544acb8061000a000c1578b5a809700c41be80628063364c018801f000a15d40608b970166012c02d8d970752275c6c2801101ea06c202dc01f08aa166409483f512a234ac0c98097108e06545f84031803e2e5c6c982f30096166402d8d97069a04a420d83f5084a254425880311a55016e00f8a2d172e5ab48d0942710861aec35f91d7235e016c6ca80f50852008c0d8808f1b8635ea034c66104b10106095801e803700d4094842303360d4c17a879503ce0034020801b02f6081201ec007007a0c840064031833e00c2033c01f0aee26a4ad4405b803e46ec36c805a80cb0e6cab391a3112603ea031c01f23922efa030cd53003d) (q (ReplayFast.packedGroup 3 0x2e5c0068003000200241b1800706fa0014031803110761a3c412804508a200cc227806b16ca06c41d38075004a18fc5b78d3717550026001800d000e00240078bab283624cc408800a801f000c0068009000e0004002800f00c625448eb8a1f112a26ac5c5400f8166001422a8591007500260018bc0800f00340018001000e0d641ee87a90f96004c5e0895100a22eac5f486f705060044a2a400780ae0004024800e8003000c5cb8001000e0d64004839d182200040038359112a475c005c063000900260018b9d1752002c07d400780062f0c0068003002e1cec39c895100122e2a000c003172e015c001801512a2) (ReplayFast.packedGroup 0 0x1330006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35127 : (runProg 6 (evenMask 217) (s35127,get4 s35127 0) p35127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h88 h92 h96 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35127 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R (R Z7138 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z980,Z4486,Z980,Z980⟩,⟨Z1765,(R Z5368 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z5866,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z147,Z3578,(R (R Z7381 u44 44) u108 108),Z147⟩,⟨Z1146,Z4701,Z1146,Z1146⟩,⟨Z1963,(R (R Z5505 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6352,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3800,(R (R (R Z7713 u44 44) u92 92) u108 108),(R Z352 u103 103)⟩,⟨(R Z1359 u92 92),(R Z4837 u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2185 u108 108),(R (R Z5634 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2964,Z6612,Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4192,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5244,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z5737 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3061,(R Z6880 u64 64),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3392,(R (R (R Z7157 u44 44) u64 64) u108 108),(R u65 Z29 65)⟩,⟨Z1009,(R Z4527 u96 96),Z1009,Z1009⟩,⟨Z1824,Z5409,Z1824,Z1824⟩,⟨Z2575,(R (R Z6002 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R Z190 u72 72),Z3632,(R Z7538 u64 64),(R Z190 u72 72)⟩,⟨(R u88 Z1182 88),Z4726,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 Z1993 39),(R Z5533 u96 96),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2769,Z6414,Z2769,Z2769⟩⟩,⟨⟨Z455,Z3857,(R (R Z7741 u44 44) u108 108),Z455⟩,⟨(R Z1407 u92 92),(R (R Z4857 u72 72) u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2232,(R Z5653 u96 96),Z2232,Z2232⟩,⟨Z2987,Z6668,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z759 80),Z4262,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1565 29),Z5278,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z5760,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7002 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R (R (R Z7277 u44 44) u64 64) u108 108),(R u65 Z63 65)⟩,⟨(R u29 Z1051 29),(R (R Z4576 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1857,Z5442,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6070,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3682,(R Z7604 u64 64),(R u14 Z262 14)⟩,⟨(R u29 Z1261 29),(R (R Z4788 u72 72) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,Z5571,Z2045,Z2045⟩,⟨Z2805,(R (R (R Z6506 u44 44) u92 92) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z524,Z3885,(R (R Z7769 u44 44) u108 108),Z524⟩,⟨(R Z1434 u12 12),(R Z4896 u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2307 45),Z5679,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3009,Z6742,Z3009,Z3009⟩⟩,⟨⟨Z901,Z4343,Z901,Z901⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5308 u56 56) u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2481 80),Z5808,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3205,Z7059,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,Z7353,(R u1 Z100 1)⟩,⟨Z1114,(R (R Z4660 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1924,(R (R Z5469 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2662,Z6138,Z2662,Z2662⟩⟩,⟨⟨Z305,Z3758,(R Z7632 u64 64),Z305⟩,⟨Z1323,(R Z4817 u72 72),Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6552,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4021 u72 72),(R (R Z7799 u44 44) u108 108),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),Z5213,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5707,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3037,Z6848,Z3037,Z3037⟩⟩,⟨⟨Z936,Z4434,Z936,Z936⟩,⟨Z1735,Z5339,Z1735,Z1735⟩,⟨(R u113 Z2512 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3260,Z7099,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R Z7144 u64 64),(R u1 Z11 1)⟩,⟨Z986,(R (R Z4498 u56 56) u120 120),Z986,Z986⟩,⟨Z1800,Z5375,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R (R Z5870 u56 56) u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3589,(R (R Z7494 u44 44) u108 108),(R Z162 u12 12)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨Z1969,Z5516,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6368,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z3816,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z366⟩,⟨Z1368,(R Z4842 u72 72),Z1368,Z1368⟩,⟨Z2189,(R (R Z5639 u56 56) u120 120),Z2189,Z2189⟩,⟨Z2970,(R (R Z6632 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4210 u96 96),(R (R (R Z7832 u44 44) u64 64) u108 108),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5249,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z5742 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6931 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3401,(R (R Z7220 u44 44) u108 108),Z35⟩,⟨Z1019,(R Z4535 u96 96),Z1019,Z1019⟩,⟨Z1831,(R (R Z5413 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6012,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R (R Z7550 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1190,(R Z4769 u72 72),Z1190,Z1190⟩,⟨(R u39 Z2000 39),(R Z5539 u96 96),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2779,(R (R Z6424 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z476 14),Z3868,Z7746,(R u14 Z476 14)⟩,⟨(R Z1411 u92 92),(R (R (R Z4872 u56 56) u72 72) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2237 u108 108),(R Z5658 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2991,(R Z6688 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z830,Z4280,Z830,Z830⟩,⟨(R u29 Z1569 29),Z5284,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,(R (R Z5784 u56 56) u120 120),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7015 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R (R Z7313 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4601,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),Z5449,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2617 113),Z6084,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3707,Z7608,Z270⟩,⟨(R u93 Z1287 93),(R (R Z4802 u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5578,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2831,(R Z6516 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z531,(R Z3988 u72 72),Z7774,Z531⟩,⟨(R u29 Z1470 29),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z5692,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,(R Z6805 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z908,Z4362,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z5812 u56 56) u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3209,Z7064,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R (R Z7363 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R Z1121 u24 24),Z4672,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1937,Z5489,Z1937,Z1937⟩,⟨Z2669,(R Z6166 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z314,Z3762,(R Z7697 u92 92),Z314⟩,⟨Z1330,(R Z4823 u72 72),Z1330,Z1330⟩,⟨Z2145,(R Z5603 u96 96),Z2145,Z2145⟩,⟨(R u113 Z2939 113),(R Z6566 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,(R Z4032 u72 72),(R Z7807 u64 64),Z551⟩,⟨(R u93 Z1493 93),Z5220,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R Z5715 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,(R (R Z6856 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z956,Z4450,Z956,Z956⟩,⟨Z1750,Z5347,Z1750,Z1750⟩,⟨(R u113 Z2516 113),Z5852,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3293,Z7105,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,Z7149,(R u65 Z21 65)⟩,⟨Z992,Z4506,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5385,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),Z5958,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3613,(R (R (R Z7515 u44 44) u92 92) u108 108),(R Z167 u12 12)⟩,⟨(R Z1172 u24 24),(R (R Z4712 u56 56) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,Z5523,Z1974,Z1974⟩,⟨Z2753,Z6380,Z2753,Z2753⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3830,(R Z7728 u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨Z1380,(R Z4847 u72 72),Z1380,Z1380⟩,⟨(R Z2211 u44 44),Z5645,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2976,(R (R Z6640 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z724,Z4230,Z724,Z724⟩,⟨(R u93 Z1535 93),Z5257,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5746 u96 96),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3083,(R (R Z6964 u44 44) u108 108),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3428,(R (R Z7258 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u88 Z1027 88),(R (R (R Z4539 u56 56) u96 96) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1840 u44 44),(R (R Z5427 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2589 49),(R Z6028 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7580 u92 92),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z4775 u72 72),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨Z2030,Z5554,Z2030,Z2030⟩,⟨(R Z2783 u120 120),Z6434,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z3876,(R (R Z7750 u44 44) u108 108),(R u76 Z489 76)⟩,⟨Z1417,(R Z4884 u72 72),Z1417,Z1417⟩,⟨Z2241,(R Z5662 u96 96),Z2241,Z2241⟩,⟨Z2996,(R Z6712 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4300 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5797,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7020 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R (R Z7325 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4607 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),Z5453,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2644,(R Z6100 u64 64),Z2644,Z2644⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3716,(R (R Z7612 u44 44) u108 108),(R (R Z295 u72 72) u78 78)⟩,⟨Z1304,(R Z4808 u72 72),Z1304,Z1304⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5582 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6531 u64 64) u92 92),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z536 u12 12),(R Z3998 u72 72),(R (R Z7779 u44 44) u108 108),(R Z536 u12 12)⟩,⟨(R u29 Z1476 29),Z5195,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,(R Z6830 u92 92),Z3028,Z3028⟩⟩,⟨⟨Z924,Z4374,Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5323 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z5816,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3235 u64 64),(R Z7084 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3538,Z7368,(R u65 Z125 65)⟩,⟨Z1128,Z4686,Z1128,Z1128⟩,⟨Z1948,Z5496,Z1948,Z1948⟩,⟨(R Z2676 u120 120),(R (R Z6208 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u39 Z320 39),Z3767,(R (R Z7704 u64 64) u92 92),(R u39 Z320 39)⟩,⟨Z1351,(R (R Z4827 u72 72) u96 96),Z1351,Z1351⟩,⟨(R Z2159 u44 44),(R Z5607 u96 96),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2950,Z6580,Z2950,Z2950⟩⟩,⟨⟨Z557,(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z7816 u64 64),Z557⟩,⟨(R u93 Z1497 93),Z5232,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z5721 u56 56) u96 96) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3047,Z6861,Z3047,Z3047⟩⟩,⟨⟨Z960,(R (R Z4456 u56 56) u120 120),Z960,Z960⟩,⟨Z1755,Z5354,Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z5856,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R (R Z7121 u44 44) u92 92) u108 108),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R (R Z7153 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z999,(R Z4518 u96 96),Z999,Z999⟩,⟨Z1818,Z5389,Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z5980,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3617,(R (R Z7524 u44 44) u108 108),(R u76 Z181 76)⟩,⟨(R u88 Z1178 88),(R (R Z4719 u56 56) u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z1984 39),Z5529,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2758 u56 56),(R Z6400 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,Z7733,(R u65 Z440 65)⟩,⟨Z1401,(R (R Z4852 u72 72) u96 96),Z1401,Z1401⟩,⟨Z2215,(R (R Z5649 u56 56) u120 120),Z2215,Z2215⟩,⟨Z2983,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4242,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5265 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5750 u96 96),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6987 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R (R Z7272 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z1039 u92 92),(R Z4546 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,Z5436,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6046,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3672,Z7589,(R u14 Z249 14)⟩,⟨(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),(R Z4782 u72 72),(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120)⟩,⟨(R u39 Z2037 39),Z5567,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2787,(R Z6496 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z501 76),Z3881,(R Z7758 u64 64),(R u76 Z501 76)⟩,⟨Z1424,(R Z4888 u72 72),Z1424,Z1424⟩,⟨(R u45 Z2300 45),Z5675,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3005,Z6725,Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5304,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2470 80),Z5801,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3195,Z7054,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R Z7344 u92 92),(R u1 Z90 1)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨(R u109 Z1905 109),(R Z5459 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u56 56),(R Z6126 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3735,(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨Z1315,(R Z4812 u72 72),Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z5586,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z6540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4007 u72 72) u96 96),(R Z7793 u64 64),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),Z5199,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z5702 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3032,Z6840,Z3032,Z3032⟩⟩,⟨⟨Z931,(R (R Z4407 u56 56) u120 120),Z931,Z931⟩,⟨Z1727,Z5335,Z1727,Z1727⟩,⟨(R u113 Z2508 113),Z5844,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3245,Z7093,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R (R Z7377 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u88 Z1135 88),(R (R Z4695 u56 56) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1957,Z5501,Z1957,Z1957⟩,⟨(R Z2680 u120 120),(R (R Z6268 u44 44) u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3793,(R Z7709 u92 92),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1355 u92 92),(R Z4833 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2180,(R (R Z5621 u56 56) u120 120),Z2180,Z2180⟩,⟨Z2959,Z6596,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z593 76),(R Z4044 u72 72),(R (R Z7821 u44 44) u108 108),(R u76 Z593 76)⟩,⟨(R u29 Z1501 29),Z5238,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z5733 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,(R (R Z6867 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z969,Z4466,Z969,Z969⟩,⟨Z1760,Z5361,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z5861,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7128,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,Z7139,(R u1 Z6 1)⟩,⟨Z983,Z4490,Z983,Z983⟩,⟨(R u39 Z1770 39),(R (R (R Z5369 u56 56) u96 96) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2529 49),Z5867,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z148,Z3581,(R (R (R Z7382 u44 44) u64 64) u108 108),Z148⟩,⟨Z1148,Z4702,Z1148,Z1148⟩,⟨Z1966,Z5507,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6358 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z3810,(R (R (R Z7714 u44 44) u92 92) u108 108),Z354⟩,⟨Z1360,(R (R Z4838 u72 72) u96 96),Z1360,Z1360⟩,⟨(R Z2186 u108 108),Z5636,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4194,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5245,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5738 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,(R Z6882 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,(R (R Z7181 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z1014 u24 24),(R Z4531 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1825,Z5410,Z1825,Z1825⟩,⟨(R u49 Z2576 49),(R (R Z6004 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3633,(R (R Z7539 u44 44) u108 108),Z194⟩,⟨(R u88 Z1183 88),Z4728,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u39 Z1996 39),(R Z5535 u96 96),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2770,Z6416,Z2770,Z2770⟩⟩,⟨⟨Z459,Z3860,Z7742,Z459⟩,⟨(R Z1408 u92 92),(R (R Z4858 u72 72) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2233,(R Z5654 u96 96),Z2233,Z2233⟩,⟨Z2988,(R Z6672 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z776,Z4266,Z776,Z776⟩,⟨(R u29 Z1566 29),Z5280,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),(R (R Z5770 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7009 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,(R Z7291 u64 64),(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),Z4584,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1860,(R Z5443 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3684,(R (R Z7605 u44 44) u108 108),Z263⟩,⟨(R u29 Z1266 29),(R Z4794 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2048,Z5572,Z2048,Z2048⟩,⟨(R u39 Z2807 39),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z528,Z3886,Z7770,Z528⟩,⟨(R Z1437 u12 12),(R Z4897 u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5688,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3011,Z6746,Z3011,Z3011⟩⟩,⟨⟨Z904,Z4346,Z904,Z904⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5309 u56 56) u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u108 108),Z5809,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3206,Z7060,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3508,(R (R Z7355 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),Z4662,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨Z2663,(R (R Z6142 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z308,Z3759,(R Z7689 u92 92),Z308⟩,⟨Z1327,(R Z4819 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R Z5598 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6556,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4022 u72 72),(R (R Z7800 u44 44) u108 108),(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),Z5217,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z5708 u96 96),Z2329,Z2329⟩,⟨Z3038,(R (R Z6849 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z941,Z4436,Z941,Z941⟩,⟨Z1736,Z5340,Z1736,Z1736⟩,⟨(R u113 Z2513 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3261,(R (R Z7100 u44 44) u108 108),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,(R (R Z7145 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z988,(R (R Z4499 u56 56) u120 120),Z988,Z988⟩,⟨Z1801,(R (R Z5378 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u113 Z2549 113),(R (R Z5871 u56 56) u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z164,Z3591,Z7496,Z164⟩,⟨(R Z1169 u24 24),(R (R Z4709 u56 56) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,(R (R Z5517 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u113 Z2726 113),(R (R Z6374 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3817,(R Z7718 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,(R Z4844 u72 72),Z1369,Z1369⟩,⟨Z2205,Z5642,Z2205,Z2205⟩,⟨Z2972,(R (R Z6634 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4215,(R Z7851 u64 64),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5254 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z5743 u56 56) u96 96) u120 120),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6948 u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R Z7240 u92 92),(R u1 Z36 1)⟩,⟨(R u88 Z1021 88),(R Z4536 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1834,(R (R Z5414 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6016,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u65 Z226 65)⟩,⟨Z1193,(R Z4771 u72 72),Z1193,Z1193⟩,⟨(R u39 Z2001 39),(R Z5541 u96 96),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2780,Z6426,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z478 14),Z3873,(R Z7747 u64 64),(R u14 Z478 14)⟩,⟨Z1412,(R Z4873 u72 72),Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R (R (R Z5659 u56 56) u96 96) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2993,(R Z6700 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4297 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5785 u56 56) u120 120),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7016 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,Z7316,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,(R (R Z5450 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2626,Z6092,Z2626,Z2626⟩⟩,⟨⟨Z283,Z3708,Z7609,Z283⟩,⟨(R u93 Z1292 93),(R Z4803 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5579,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6518 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z533 u12 12),(R Z3991 u72 72),(R Z7775 u64 64),(R Z533 u12 12)⟩,⟨(R u29 Z1472 29),(R Z4901 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z5693,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z6810,Z3023,Z3023⟩⟩,⟨⟨Z920,Z4366,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),(R (R Z5813 u56 56) u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3211,Z7066,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,Z7364,(R u65 Z116 65)⟩,⟨(R u88 Z1122 88),Z4673,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1940,(R (R Z5490 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2670,(R Z6168 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u39 Z315 39),Z3763,(R (R (R Z7698 u44 44) u92 92) u108 108),(R u39 Z315 39)⟩,⟨Z1341,(R Z4824 u72 72),Z1341,Z1341⟩,⟨Z2146,(R (R (R Z5604 u56 56) u96 96) u120 120),Z2146,Z2146⟩,⟨Z2942,(R Z6568 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z554,(R (R (R Z4033 u56 56) u72 72) u120 120),Z7809,Z554⟩,⟨(R u93 Z1494 93),Z5221,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5716 u96 96),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3044,Z6857,Z3044,Z3044⟩⟩,⟨⟨Z957,Z4452,Z957,Z957⟩,⟨Z1751,(R (R Z5348 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2517 113),(R (R Z5853 u56 56) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3296,(R Z7118 u92 92),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z7150,(R u65 Z22 65)⟩,⟨Z993,Z4508,Z993,Z993⟩,⟨(R Z1814 u103 103),(R (R Z5386 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z5974,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3614,(R Z7517 u92 92),(R u76 Z175 76)⟩,⟨(R Z1173 u24 24),(R (R Z4714 u56 56) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,Z5525,Z1975,Z1975⟩,⟨Z2754,Z6386,Z2754,Z2754⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3833,(R (R Z7729 u64 64) u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨Z1381,(R Z4848 u72 72),Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z5646,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2978,(R (R Z6644 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4238 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5259 u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2394 45),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3089,(R Z6970 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,(R (R Z7265 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u88 Z1028 88),(R (R (R Z4540 u56 56) u96 96) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1845,Z5428,Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z6030,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R (R (R Z7581 u44 44) u92 92) u108 108),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z4777 u72 72),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u39 Z2032 39),(R (R Z5555 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2784 u120 120),Z6440,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z495,Z3878,(R (R Z7751 u44 44) u108 108),Z495⟩,⟨Z1418,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1418,Z1418⟩,⟨(R u45 Z2297 45),(R (R Z5668 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2997,Z6717,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4308,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5798 u56 56) u120 120),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3181 u64 64),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3493,Z7326,Z87⟩,⟨(R u93 Z1088 93),(R (R Z4608 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,(R Z5454 u96 96),Z1871,Z1871⟩,⟨Z2648,Z6114,Z2648,Z2648⟩⟩,⟨⟨(R Z296 u72 72),Z3719,(R (R Z7613 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1307,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1307,Z1307⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5583 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6532 u64 64) u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4000 u72 72),(R (R Z7780 u44 44) u108 108),(R Z537 u12 12)⟩,⟨(R u29 Z1477 29),Z5196,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5699,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,(R Z6831 u92 92),Z3029,Z3029⟩⟩,⟨⟨Z925,Z4394,Z925,Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5328,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z5838,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,Z7086,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R (R Z7370 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1132 88),Z4692,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1951,Z5498,Z1951,Z1951⟩,⟨(R Z2677 u120 120),Z6224,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z340,Z3769,(R (R (R Z7705 u44 44) u92 92) u108 108),Z340⟩,⟨Z1352,(R Z4828 u72 72),Z1352,Z1352⟩,⟨Z2170,(R (R Z5613 u56 56) u120 120),Z2170,Z2170⟩,⟨Z2952,Z6584,Z2952,Z2952⟩⟩,⟨⟨Z558,(R Z4040 u72 72),(R Z7817 u64 64),Z558⟩,⟨(R u93 Z1498 93),Z5233,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R Z5722 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,(R Z6862 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z962,Z4458,Z962,Z962⟩,⟨Z1756,Z5358,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3313 u96 96),(R Z7124 u92 92),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z7154 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1003,(R Z4519 u96 96),Z1003,Z1003⟩,⟨Z1819,(R (R Z5399 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z5986 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3618,(R Z7530 u64 64),(R u76 Z182 76)⟩,⟨(R u88 Z1179 88),(R (R Z4720 u56 56) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z1987 39),Z5530,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2759,(R Z6406 u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z446 65),Z3850,(R (R Z7734 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1402,(R (R Z4854 u72 72) u96 96),Z1402,Z1402⟩,⟨Z2229,Z5650,Z2229,Z2229⟩,⟨Z2984,Z6655,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z755 80),Z4246,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),(R Z5266 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),(R Z5751 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6989 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R (R Z7273 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1042,(R Z4547 u96 96),Z1042,Z1042⟩,⟨Z1851,Z5438,Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R Z6060 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3675,(R (R Z7590 u44 44) u108 108),(R u14 Z255 14)⟩,⟨Z1254,(R Z4783 u72 72),Z1254,Z1254⟩,⟨(R u39 Z2039 39),(R (R Z5568 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u39 Z2801 39),(R Z6498 u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z505,Z3882,(R Z7762 u64 64),Z505⟩,⟨Z1426,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1426,Z1426⟩,⟨(R u45 Z2302 45),(R (R Z5676 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3006,Z6734,Z3006,Z3006⟩⟩,⟨⟨Z883,Z4320,Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),Z5305,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2471 80),Z5802,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3196,Z7055,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R Z7345 u92 92),(R u1 Z91 1)⟩,⟨Z1102,Z4620,Z1102,Z1102⟩,⟨(R u109 Z1906 109),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2652,Z6130,Z2652,Z2652⟩⟩,⟨⟨Z300,Z3737,Z7618,Z300⟩,⟨Z1317,(R Z4813 u72 72),Z1317,Z1317⟩,⟨(R u109 Z2115 109),Z5588,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2901 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4011 u72 72),(R Z7795 u64 64),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3033,(R (R Z6841 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨Z932,Z4418,Z932,Z932⟩,⟨Z1729,(R (R Z5336 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z5845,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3246,(R Z7096 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R (R Z7378 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u88 Z1136 88),(R (R Z4696 u56 56) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1960,Z5502,Z1960,Z1960⟩,⟨Z2681,Z6280,Z2681,Z2681⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3794,(R Z7710 u92 92),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1356 u92 92),(R (R (R Z4834 u56 56) u72 72) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2182,Z5622,Z2182,Z2182⟩,⟨Z2961,(R Z6600 u64 64),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4046 u72 72),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1502 29),Z5240,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z5734 u56 56) u96 96) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,(R (R (R Z6868 u44 44) u64 64) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z970,Z4468,Z970,Z970⟩,⟨Z1761,Z5362,Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R (R Z5863 u56 56) u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3317,(R (R Z7130 u44 44) u108 108),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z7140,(R u1 Z9 1)⟩,⟨Z984,Z4494,Z984,Z984⟩,⟨Z1789,(R Z5371 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z5868,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z154,Z3582,(R Z7396 u64 64),Z154⟩,⟨Z1161,Z4703,Z1161,Z1161⟩,⟨Z1967,Z5508,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6360 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3811,(R (R (R Z7715 u44 44) u92 92) u108 108),Z357⟩,⟨Z1362,(R Z4839 u72 72),Z1362,Z1362⟩,⟨Z2187,Z5637,Z2187,Z2187⟩,⟨Z2968,(R Z6628 u64 64),Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4202,(R (R Z7830 u44 44) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z5246,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2381 u78 78),(R (R (R Z5739 u56 56) u96 96) u120 120),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6890 u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,(R Z7204 u92 92),(R u65 Z31 65)⟩,⟨(R u88 Z1016 88),(R Z4533 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1828,Z5411,Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6006,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R (R Z7546 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u88 Z1184 88),Z4730,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1998 39),(R Z5537 u96 96),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2777,Z6420,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z465 14),Z3861,Z7743,(R u14 Z465 14)⟩,⟨(R Z1409 u92 92),(R Z4861 u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2235,(R Z5656 u96 96),Z2235,Z2235⟩,⟨Z2989,Z6676,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4270 u96 96),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5281 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z5775 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7013,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R Z7309 u92 92),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),Z4593,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,Z5447,Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R (R Z6076 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3688,Z7606,(R u14 Z264 14)⟩,⟨(R u93 Z1281 93),(R (R (R Z4795 u56 56) u72 72) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2056 u56 56),(R (R Z5573 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2809 u56 56),(R Z6510 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z529,(R (R Z3958 u56 56) u120 120),Z7771,Z529⟩,⟨(R Z1439 u12 12),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2313 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,(R Z6795 u92 92),Z3012,Z3012⟩⟩,⟨⟨Z906,(R (R Z4354 u56 56) u120 120),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5310,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z5810,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3207,(R (R Z7061 u44 44) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,Z7358,(R u1 Z103 1)⟩,⟨(R Z1118 u24 24),Z4666,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1934,(R (R Z5477 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2664,(R (R Z6144 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u39 Z309 39),Z3760,(R (R (R Z7690 u44 44) u92 92) u108 108),(R u39 Z309 39)⟩,⟨Z1328,(R Z4821 u72 72),Z1328,Z1328⟩,⟨Z2133,(R Z5599 u96 96),Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4024 u72 72),(R (R Z7801 u44 44) u108 108),(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,Z6853,Z3041,Z3041⟩⟩,⟨⟨Z953,Z4442,Z953,Z953⟩,⟨Z1737,(R Z5341 u96 96),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z5850,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,Z7101,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,Z7147,(R u65 Z19 65)⟩,⟨Z989,(R (R Z4500 u56 56) u120 120),Z989,Z989⟩,⟨Z1811,Z5383,Z1811,Z1811⟩,⟨(R u113 Z2550 113),Z5954,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3594,(R Z7500 u64 64),(R Z165 u12 12)⟩,⟨(R Z1170 u24 24),(R (R Z4710 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,Z5520,Z1972,Z1972⟩,⟨Z2731,(R (R Z6376 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z375 u16 16),Z3823,(R (R Z7722 u64 64) u92 92),(R Z375 u16 16)⟩,⟨Z1370,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1370,Z1370⟩,⟨Z2209,(R (R Z5643 u56 56) u120 120),Z2209,Z2209⟩,⟨Z2973,(R (R Z6636 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4220,(R Z7852 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5255,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R Z5744 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3079,Z6956,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3422,(R (R (R Z7241 u44 44) u92 92) u108 108),(R u1 Z37 1)⟩,⟨(R u88 Z1022 88),(R (R (R Z4537 u56 56) u96 96) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1837,Z5419,Z1837,Z1837⟩,⟨(R u49 Z2587 49),Z6024,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,Z7552,(R u65 Z227 65)⟩,⟨Z1200,(R Z4772 u72 72),Z1200,Z1200⟩,⟨(R u39 Z2002 39),(R (R Z5547 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2781 u120 120),Z6428,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),Z3874,(R (R Z7748 u44 44) u108 108),(R Z483 u12 12)⟩,⟨Z1414,(R Z4874 u72 72),Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R Z5660 u96 96),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2994,Z6704,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4298 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5295,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5786,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7017 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7323,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u108 108),Z5451,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,Z6096,Z2628,Z2628⟩⟩,⟨⟨Z292,Z3710,Z7610,Z292⟩,⟨(R u93 Z1293 93),(R Z4804 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5580,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2835 u120 120),(R Z6522 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z534 u12 12),(R Z3992 u72 72),(R (R Z7776 u44 44) u108 108),(R Z534 u12 12)⟩,⟨(R u29 Z1473 29),(R Z4902 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3025,(R (R Z6811 u44 44) u108 108),Z3025,Z3025⟩⟩,⟨⟨Z921,Z4368,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5320,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z5814,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3233 u64 64),(R Z7067 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z7365,(R u65 Z117 65)⟩,⟨(R u88 Z1124 88),(R (R Z4680 u56 56) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1943,Z5491,Z1943,Z1943⟩,⟨Z2674,Z6180,Z2674,Z2674⟩⟩,⟨⟨Z317,Z3764,(R Z7700 u92 92),Z317⟩,⟨Z1342,(R Z4825 u72 72),Z1342,Z1342⟩,⟨Z2156,(R Z5605 u96 96),Z2156,Z2156⟩,⟨Z2946,(R (R Z6574 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z555,(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z7811 u64 64),Z555⟩,⟨(R u93 Z1495 93),(R Z5224 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z5718 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3045,Z6858,Z3045,Z3045⟩⟩,⟨⟨Z958,(R (R Z4454 u56 56) u120 120),Z958,Z958⟩,⟨Z1752,Z5349,Z1752,Z1752⟩,⟨(R u113 Z2518 113),Z5854,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3302,(R Z7119 u92 92),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R Z7151 u64 64),(R u65 Z23 65)⟩,⟨Z997,Z4510,Z997,Z997⟩,⟨Z1815,Z5387,Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z5976,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3615,(R Z7520 u92 92),(R u76 Z176 76)⟩,⟨(R u88 Z1175 88),(R (R Z4716 u56 56) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1976,Z5527,Z1976,Z1976⟩,⟨(R Z2755 u56 56),Z6392,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3843,(R (R Z7731 u64 64) u92 92),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z4849 u72 72) u96 96),Z1382,Z1382⟩,⟨(R Z2213 u44 44),(R (R Z5647 u56 56) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2979,(R (R Z6648 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4239 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1553,(R Z5261 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3099 u108 108),(R Z6984 u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,Z7269,(R u1 Z41 1)⟩,⟨Z1031,(R Z4541 u96 96),Z1031,Z1031⟩,⟨Z1847,Z5429,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6034,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z3656,(R Z7583 u92 92),Z244⟩,⟨(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R (R (R Z4780 u56 56) u72 72) u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120)⟩,⟨(R u39 Z2034 39),Z5556,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2785,(R Z6446 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z499 76),Z3879,(R (R Z7752 u44 44) u108 108),(R u76 Z499 76)⟩,⟨Z1420,(R Z4886 u72 72),Z1420,Z1420⟩,⟨(R u45 Z2298 45),Z5669,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2998,Z6718,Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4312,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5301,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5799,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3182 u64 64),(R Z7035 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7328,Z88⟩,⟨Z1091,Z4612,Z1091,Z1091⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5455 u96 96),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2649 u56 56),Z6118,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3722,(R (R Z7614 u44 44) u108 108),(R (R Z297 u72 72) u78 78)⟩,⟨Z1309,(R Z4810 u72 72),Z1309,Z1309⟩,⟨Z2083,Z5584,Z2083,Z2083⟩,⟨(R Z2839 u103 103),Z6536,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4002 u72 72),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u76 Z539 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5197 u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),Z5700,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3030,(R (R (R Z6832 u44 44) u92 92) u108 108),Z3030,Z3030⟩⟩,⟨⟨Z926,Z4402,Z926,Z926⟩,⟨Z1712,Z5331,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3242,(R (R Z7088 u44 44) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7375,(R u65 Z127 65)⟩,⟨(R u88 Z1133 88),(R (R Z4693 u56 56) u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1953,(R (R Z5499 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2678,Z6260,Z2678,Z2678⟩⟩,⟨⟨Z343,Z3773,(R Z7706 u92 92),Z343⟩,⟨Z1353,(R Z4829 u72 72),Z1353,Z1353⟩,⟨Z2171,Z5614,Z2171,Z2171⟩,⟨Z2953,Z6588,Z2953,Z2953⟩⟩,⟨⟨Z564,(R Z4042 u72 72),(R (R Z7819 u44 44) u108 108),Z564⟩,⟨(R u93 Z1499 93),Z5234,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5723 u96 96),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3049,(R (R Z6863 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z967,Z4462,Z967,Z967⟩,⟨Z1758,(R (R Z5359 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2522,(R (R Z5858 u56 56) u120 120),Z2522,Z2522⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7126 u92 92),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R (R Z7155 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1004,(R Z4525 u96 96),Z1004,Z1004⟩,⟨Z1821,(R (R Z5404 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z5996,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z183,Z3619,(R (R Z7532 u44 44) u108 108),Z183⟩,⟨(R u88 Z1180 88),Z4722,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z1989 39),Z5531,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2760 u56 56),(R Z6408 u92 92),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7738,(R u65 Z447 65)⟩,⟨Z1404,(R (R (R (R Z4855 u56 56) u72 72) u96 96) u120 120),Z1404,Z1404⟩,⟨Z2230,Z5651,Z2230,Z2230⟩,⟨Z2985,Z6656,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z757 80),Z4250,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),(R Z5267 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),(R Z5752 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z6991 u64 64) u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R (R Z7274 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),(R Z4550 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R (R Z5439 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z6064,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3679,Z7597,(R u14 Z258 14)⟩,⟨(R u29 Z1255 29),(R Z4786 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2041,Z5569,Z2041,Z2041⟩,⟨Z2802,(R Z6500 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R Z510 u78 78),Z3883,(R Z7767 u64 64),(R Z510 u78 78)⟩,⟨Z1428,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1428,Z1428⟩,⟨(R u45 Z2303 45),Z5677,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3007,Z6735,Z3007,Z3007⟩⟩,⟨⟨Z894,Z4322,Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),Z5306,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2476 80),(R (R Z5803 u56 56) u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3197,(R Z7057 u92 92),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R (R (R Z7346 u44 44) u92 92) u108 108),(R u1 Z92 1)⟩,⟨Z1105,Z4656,Z1105,Z1105⟩,⟨(R u109 Z1917 109),(R Z5461 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2653 u56 56),Z6132,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z302,Z3741,(R Z7622 u64 64),Z302⟩,⟨Z1321,(R Z4814 u72 72),Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z5589,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2916,(R (R Z6544 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z544 76),(R Z4015 u72 72),(R (R Z7797 u44 44) u108 108),(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),Z5205,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3034,Z6845,Z3034,Z3034⟩⟩,⟨⟨Z933,Z4422,Z933,Z933⟩,⟨Z1730,Z5337,Z1730,Z1730⟩,⟨(R u113 Z2510 113),Z5846,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3258,Z7097,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z139,Z3574,(R (R Z7379 u44 44) u108 108),Z139⟩,⟨(R u88 Z1137 88),Z4697,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1961,(R (R Z5503 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u49 Z2682 49),(R Z6290 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3795,(R (R Z7711 u64 64) u92 92),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1357 u92 92),(R Z4835 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2183 u108 108),Z5624,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2962,(R (R Z6602 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4048 u72 72),(R (R Z7823 u44 44) u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5242,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),(R Z5735 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3054,(R Z6873 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z971,(R Z4470 u96 96),Z971,Z971⟩,⟨Z1762,(R Z5363 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R (R Z5864 u56 56) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z7135,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3327,Z7143,(R u1 Z10 1)⟩,⟨Z985,Z4496,Z985,Z985⟩,⟨Z1799,Z5373,Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R (R Z5869 u56 56) u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z160,Z3585,(R Z7490 u92 92),Z160⟩,⟨Z1164,Z4704,Z1164,Z1164⟩,⟨Z1968,(R Z5510 u96 96),Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6366,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z3813,(R (R (R Z7716 u44 44) u92 92) u108 108),Z360⟩,⟨Z1365,(R Z4840 u72 72),Z1365,Z1365⟩,⟨(R Z2188 u108 108),Z5638,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2969,(R (R Z6630 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4206,(R (R (R Z7831 u44 44) u64 64) u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5247 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,(R Z5740 u96 96),Z2382,Z2382⟩,⟨(R Z3074 u64 64),(R (R Z6925 u44 44) u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,(R (R Z7208 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1018,(R Z4534 u96 96),Z1018,Z1018⟩,⟨Z1830,(R (R Z5412 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6008,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R (R Z7547 u44 44) u108 108),(R u1 Z200 1)⟩,⟨Z1186,Z4732,Z1186,Z1186⟩,⟨(R u39 Z1999 39),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2778,(R (R Z6422 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z466 14),Z3866,Z7745,(R u14 Z466 14)⟩,⟨(R Z1410 u92 92),(R (R (R Z4864 u56 56) u72 72) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2236 u108 108),(R Z5657 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,Z6680,Z2990,Z2990⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4276,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R u29 Z1568 29),Z5283,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7014,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,Z7311,(R u65 Z66 65)⟩,⟨Z1065,Z4596,Z1065,Z1065⟩,⟨(R Z1865 u108 108),Z5448,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),Z6080,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3691,Z7607,(R u14 Z267 14)⟩,⟨(R u93 Z1286 93),(R Z4800 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,(R (R Z5577 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2828,(R Z6512 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z530,Z3963,Z7773,Z530⟩,⟨(R u29 Z1468 29),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5690,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3016,(R (R Z6799 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z907,Z4360,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5311,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z5811 u56 56) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3208,Z7062,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,Z7362,(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),Z4670,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1936,Z5480,Z1936,Z1936⟩,⟨Z2668,Z6148,Z2668,Z2668⟩⟩,⟨⟨(R u39 Z310 39),Z3761,(R (R Z7696 u64 64) u92 92),(R u39 Z310 39)⟩,⟨Z1329,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1329,Z1329⟩,⟨Z2136,(R Z5601 u96 96),Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6564,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z550,(R Z4030 u72 72),(R (R (R Z7802 u44 44) u64 64) u108 108),Z550⟩,⟨(R u93 Z1492 93),Z5219,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R Z5714 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,(R Z6855 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z954,Z4446,Z954,Z954⟩,⟨Z1749,Z5342,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z5851,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3291,Z7103,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3335,Z7148,(R u65 Z20 65)⟩,⟨Z991,Z4502,Z991,Z991⟩,⟨(R Z1812 u103 103),Z5384,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),Z5956,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3595,(R Z7513 u92 92),(R Z166 u12 12)⟩,⟨(R Z1171 u24 24),(R (R Z4711 u56 56) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1973,(R Z5521 u96 96),Z1973,Z1973⟩,⟨Z2734,Z6379,Z2734,Z2734⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3825,(R Z7724 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨Z1376,(R Z4846 u72 72),Z1376,Z1376⟩,⟨(R Z2210 u44 44),Z5644,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2975,(R (R Z6638 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4226,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1533 93),Z5256,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),(R Z5745 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3080,(R Z6958 u64 64),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R (R Z7250 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1025,(R (R (R Z4538 u56 56) u96 96) u120 120),Z1025,Z1025⟩,⟨(R Z1839 u44 44),Z5424,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2588 49),(R Z6026 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R Z7556 u64 64),(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),(R (R Z4773 u72 72) u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u39 Z2003 39),Z5550,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2782 u120 120),Z6432,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),Z3875,(R (R Z7749 u44 44) u108 108),(R u76 Z488 76)⟩,⟨Z1415,(R Z4875 u72 72),Z1415,Z1415⟩,⟨(R Z2240 u108 108),(R Z5661 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2995,(R Z6706 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4299 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5296,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5788,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3158,(R (R Z7019 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z7324,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4606 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u108 108),Z5452,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2642,(R Z6098 u64 64),Z2642,Z2642⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3715,(R Z7611 u64 64),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),(R Z4806 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5581 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6524 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z535 u12 12),(R Z3995 u72 72),(R (R Z7778 u44 44) u108 108),(R Z535 u12 12)⟩,⟨(R u29 Z1474 29),(R Z4903 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z5697,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,(R Z6817 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z923,Z4370,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5322,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z5815,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3234 u64 64),Z7082,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z7366,(R u65 Z118 65)⟩,⟨(R u88 Z1125 88),Z4682,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1946,(R (R Z5495 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2675 u120 120),(R Z6192 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u39 Z318 39),Z3765,(R Z7703 u92 92),(R u39 Z318 39)⟩,⟨Z1350,(R Z4826 u72 72),Z1350,Z1350⟩,⟨(R Z2157 u44 44),(R Z5606 u96 96),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2947,(R (R Z6576 u44 44) u108 108),Z2947,Z2947⟩⟩,⟨⟨Z556,(R (R (R Z4035 u56 56) u72 72) u120 120),(R Z7814 u64 64),Z556⟩,⟨(R u93 Z1496 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R Z5720 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3046,Z6860,Z3046,Z3046⟩⟩,⟨⟨Z959,(R (R Z4455 u56 56) u120 120),Z959,Z959⟩,⟨Z1753,(R Z5352 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z5855,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3311 u120 120),(R Z7120 u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R (R Z7152 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z998,Z4512,Z998,Z998⟩,⟨(R Z1817 u103 103),Z5388,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),Z5978,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z177,Z3616,(R (R Z7521 u64 64) u92 92),Z177⟩,⟨(R u88 Z1177 88),(R (R Z4718 u56 56) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u39 Z1983 39),(R (R Z5528 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2757 u56 56),(R Z6398 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z429 u13 13),Z3847,(R (R Z7732 u64 64) u92 92),(R Z429 u13 13)⟩,⟨Z1383,(R (R Z4850 u72 72) u96 96),Z1383,Z1383⟩,⟨(R Z2214 u44 44),(R (R Z5648 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2982,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4240 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R (R Z6985 u44 44) u92 92) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R Z7271 u64 64),(R u1 Z42 1)⟩,⟨(R u88 Z1034 88),(R Z4545 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1848,(R Z5432 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z6036,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3671,(R (R Z7587 u64 64) u92 92),Z247⟩,⟨(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),(R Z4781 u72 72),(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120)⟩,⟨(R u39 Z2035 39),Z5558,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2786 u120 120),(R Z6448 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z500 76),Z3880,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u76 Z500 76)⟩,⟨Z1422,(R Z4887 u72 72),Z1422,Z1422⟩,⟨(R u45 Z2299 45),Z5673,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R Z6720 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u96 96),(R (R Z5303 u56 56) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2469,Z5800,Z2469,Z2469⟩,⟨Z3183,(R (R Z7046 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R Z7331 u64 64),(R u1 Z89 1)⟩,⟨Z1095,Z4616,Z1095,Z1095⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5457 u96 96),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2650 u56 56),Z6120,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z3733,(R (R Z7616 u44 44) u108 108),(R Z298 u78 78)⟩,⟨Z1310,(R Z4811 u72 72),Z1310,Z1310⟩,⟨(R u45 Z2084 45),Z5585,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,Z6538,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4006 u72 72) u96 96),(R Z7790 u64 64),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),Z5198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5701,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3031,(R (R Z6838 u64 64) u92 92),Z3031,Z3031⟩⟩,⟨⟨Z927,Z4404,Z927,Z927⟩,⟨Z1723,Z5333,Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R (R Z5843 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3244,Z7089,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7376 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1134 88),(R (R Z4694 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1956,Z5500,Z1956,Z1956⟩,⟨(R Z2679 u120 120),(R (R Z6266 u44 44) u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3774,(R Z7707 u92 92),(R Z347 u72 72)⟩,⟨(R Z1354 u92 92),(R Z4831 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2179,Z5620,Z2179,Z2179⟩,⟨Z2958,Z6592,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4043 u72 72),(R (R Z7820 u44 44) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1500,(R Z5236 u96 96),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5724 u96 96),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3050,(R (R Z6865 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨Z968,Z4464,Z968,Z968⟩,⟨Z1759,Z5360,Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R (R Z5859 u56 56) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3315 u96 96) u120 120),(R (R Z7127 u64 64) u92 92),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R (R Z7156 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1005,(R Z4526 u96 96),Z1005,Z1005⟩,⟨Z1822,(R (R Z5408 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2574,Z5998,Z2574,Z2574⟩⟩,⟨⟨(R u76 Z187 76),Z3620,Z7535,(R u76 Z187 76)⟩,⟨(R u88 Z1181 88),Z4724,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z1990 39),(R Z5532 u96 96),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2768,Z6412,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z452 65),Z3855,(R Z7740 u64 64),(R u65 Z452 65)⟩,⟨Z1406,(R (R Z4856 u72 72) u96 96),Z1406,Z1406⟩,⟨Z2231,Z5652,Z2231,Z2231⟩,⟨Z2986,Z6664,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z758 80),Z4254,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3105,(R (R Z6994 u44 44) u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R (R Z7275 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u29 Z1050 29),(R Z4551 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1856,Z5441,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6068,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3680,(R (R Z7598 u44 44) u108 108),(R u14 Z261 14)⟩,⟨(R u29 Z1260 29),(R Z4787 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2043,Z5570,Z2043,Z2043⟩,⟨(R u39 Z2804 39),(R Z6503 u92 92),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z512,Z3884,(R Z7768 u64 64),Z512⟩,⟨Z1431,(R Z4895 u72 72),Z1431,Z1431⟩,⟨(R u45 Z2306 45),Z5678,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3008,(R Z6737 u92 92),Z3008,Z3008⟩⟩,⟨⟨Z900,(R Z4326 u96 96),Z900,Z900⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5307 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2477 80),(R (R Z5807 u56 56) u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3199,Z7058,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3505,(R (R Z7352 u64 64) u92 92),(R u1 Z99 1)⟩,⟨Z1113,(R (R Z4658 u56 56) u120 120),Z1113,Z1113⟩,⟨(R Z1920 u103 103),(R Z5462 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2654 u56 56),Z6136,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u39 Z304 39),Z3756,(R Z7631 u64 64),(R u39 Z304 39)⟩,⟨Z1322,(R (R Z4815 u72 72) u96 96),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z5593,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4016 u72 72),(R (R Z7798 u44 44) u108 108),(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),Z5212,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5705,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3035,(R Z6847 u64 64),Z3035,Z3035⟩⟩,⟨⟨Z934,(R Z4426 u96 96),Z934,Z934⟩,⟨Z1733,Z5338,Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R (R Z5847 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3259,Z7098,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R (R Z7380 u44 44) u108 108),Z141⟩,⟨Z1140,Z4699,Z1140,Z1140⟩,⟨Z1962,(R (R Z5504 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z6350,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3799,(R (R (R Z7712 u44 44) u92 92) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,(R Z4836 u72 72),Z1358,Z1358⟩,⟨(R Z2184 u108 108),Z5633,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2963,(R (R Z6604 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4190,(R (R Z7825 u44 44) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1504 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),(R Z5736 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3056,(R Z6877 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z979,Z4478,Z979,Z979⟩,⟨Z1763,(R Z5364 u96 96),Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R (R Z5865 u56 56) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,Z7137,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35127 ok35127)
