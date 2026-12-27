import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 8560117995003019984918) (lf 57349)) (node (lf 2080563215) (lf 684626310882066448) (lf 2080563215) (lf 2080563215)) (node (lf 101717107974297) (lf 1008918473160097822) (lf 101717107974297) (lf 101717107974297)) (node (lf 598041) (lf 1071941933532561430) (lf 598041) (lf 598041))) (node (node (lf 80396297311661228071944203) (lf 3342673) (lf 8781713118765142343716) (lf 80396297311661228071944203)) (node (lf 26940786647049) (lf 100065222246416) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 98967589650476) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 1062963871671484496) (lf 1925349) (lf 1925349))) (node (node (lf 3288473613) (lf 878287699444989976) (lf 9003074065242245660740) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 94568200896536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127556839309448) (lf 900825483825446976) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943819) (lf 936823494653034504) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 112163272884264) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740181) (lf 8265006121918684200988) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085524113) (lf 828747552714588168) (lf 123709085524113) (lf 123709085524113)) (node (lf 14020088513050675216444) (lf 8707601871202370748430) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3375405) (lf 8781397866791225835556) (lf 872488965)) (node (lf 6509797393) (lf 7379400270195359711248) (lf 6509797393) (lf 6509797393)) (node (lf 1548443) (lf 810742494416699432) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1098968479434702884) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 9076626837863919976486) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 9664315408) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 123156845821996) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 5239505895649074839560) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559497) (lf 1134996726496591896) (lf 9076870070726705397868) (lf 114910844559497)) (node (lf 8781505959783715651750) (lf 109961363914776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132727140365) (lf 9298113881832055013440) (lf 51132727140365) (lf 51132727140365)) (node (lf 13503516619794991923246) (lf 8559928838321111941132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253401) (lf 94568939372588) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 94560953106462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7852433477) (lf 828747552983023628) (lf 7852433477) (lf 7852433477)) (node (lf 140753462083774) (lf 936826793187917838) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 7674674287159932289060) (lf 2617368583)) (node (lf 1351717) (lf 9663922192) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 963870381587218472) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 96767425691696) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 3473789) (lf 8560172052492199690288) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 702645109988229144) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98530627489893313900199942) (lf 11677581358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 1152999579059339272) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161436819) (lf 954870333855924252) (lf 14161436819) (lf 14161436819)) (node (lf 91880723694654925561987088) (lf 783712100156686364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306960629957) (lf 138551887888456) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329169461) (lf 7674593209172499939340) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 204809) (lf 963869287243235380) (lf 204809) (lf 204809)) (node (lf 135802505339063) (lf 1008900880973791262) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 882790748645785614) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3547567) (lf 738671707447132180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 1062939679261245476) (lf 79790579942186610048679940)) (node (lf 819750800901554310) (lf 8264916043329066860560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592287) (lf 13690830888) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 107762541969476) (lf 794705) (lf 794705))) (node (node (lf 95667176464518) (lf 878297594512916496) (lf 936849882932101176) (lf 95667176464518)) (node (lf 8707709974640019669132) (lf 10200793112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 116560312827956) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1153012773199069192) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235091) (lf 116561319460894) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 10469310492) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 123159530176596) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577781975) (lf 8707800028486463782924) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 112163272900684) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 1135006070465789982) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272597) (lf 936833944576983060) (lf 6510272597) (lf 6510272597)) (node (lf 3211535) (lf 9003074038853966594068) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548869) (lf 3277089) (lf 1044917583901933590) (lf 548869)) (node (lf 4362330141) (lf 7379382255796850196496) (lf 4362330141) (lf 4362330141)) (node (lf 864792845495992472) (lf 639006) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 747687708499165220) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3359067) (lf 1153052357497307172) (lf 11476787339)) (node (lf 57727112224777) (lf 8265006115321614434320) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 9298023798844391161900) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 1062977065811017832) (lf 1925351) (lf 1925351))) (node (node (lf 5435957257) (lf 107212584583192) (lf 1062977062656868422) (lf 5435957257)) (node (lf 105015240155303) (lf 7896017195049270280216) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302214667) (lf 9298059838636526469184) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279848181766) (lf 117658683621416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 8265042150715703230492) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329702032) (lf 1044920334828765192) (lf 123159329702032) (lf 123159329702032)) (node (lf 1153060609204256956) (lf 1153011674090078222) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 6789194542823244169252) (lf 1409392645)) (node (lf 6510092313) (lf 85771570872336) (lf 6510092313) (lf 6510092313)) (node (lf 1466539) (lf 94563234840616) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 828753601303609382) (lf 6510321693) (lf 6510321693))) (node (node (lf 112709673787531) (lf 3309935) (lf 8707800042780114944038) (lf 112709673787531)) (node (lf 26941055131685) (lf 9298113855443775946768) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681079912863791333380) (lf 7896026214343152943150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 6789032397843495747592) (lf 7315693637) (lf 7315693637))) (node (node (lf 936845489248256140) (lf 107212853018652) (lf 1153056760375722092) (lf 936845489248256140)) (node (lf 8781505959233624260750) (lf 963853888912998424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 9298167925027583557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 6125057699778824273932) (lf 1990771) (lf 1990771))) (node (node (lf 1677910025) (lf 1008900885470511148) (lf 1677910025) (lf 1677910025)) (node (lf 65424767508519) (lf 105557411561502) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 1044920335097200652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248821441) (lf 9002947934765865107470) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 9002839860469435924516) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 864770297587630096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559197) (lf 954868679756480552) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 1071953478740197424) (lf 16980353181) (lf 16980353181))) (node (node (lf 25840603750411) (lf 107212852977692) (lf 9002947953457562779696) (lf 25840603750411)) (node (lf 130303739125901) (lf 85772107743256) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 138550143057966) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 6789140484234552836104) (lf 1892455) (lf 1892455))) (node (node (lf 46731190509587) (lf 10940022812) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526737) (lf 954848888546902044) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117504253868195217548) (lf 117661435084876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664461493) (lf 8560081960708442816524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462613) (lf 918841539252813888) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 954858784151683102) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 1062934733740933134) (lf 7986667591) (lf 7986667591)) (node (lf 3260681) (lf 9002749779680795328532) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014209030) (lf 3162439) (lf 140748494782500) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 7822203192758487072784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 1008922871206674472) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668572) (lf 1071964473856475204) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1140973581) (lf 900809545336029200) (lf 9076843020541638803512) (lf 1140973581)) (node (lf 26941189349391) (lf 810731499300388888) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259970569) (lf 138550545711156) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8560081958509419560968) (lf 1908841) (lf 1908841))) (node (node (lf 117110136316053) (lf 1335326) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 783712102304301084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 138552827412566) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 1153049057351761932) (lf 974965) (lf 974965))) (node (node (lf 1946329101) (lf 123156241842254) (lf 1946329101) (lf 1946329101)) (node (lf 35737953558569) (lf 900825483422728222) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272585) (lf 1098963531162615828) (lf 6510272585) (lf 6510272585)) (node (lf 3326223) (lf 6125057705276382412822) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1153051257046138902) (lf 1204359)) (node (lf 6509813785) (lf 8264825971336519286800) (lf 6509813785) (lf 6509813785)) (node (lf 499755) (lf 14227767326) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 792723702625468452) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3539291) (lf 8560081975002093977638) (lf 1155085)) (node (lf 57728185999369) (lf 7896107262643771342864) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231119024) (lf 9298059827641410191404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 1071986464089030764) (lf 1990891) (lf 1990891))) (node (node (lf 97316511015053) (lf 878307490654584856) (lf 8707908152260916215888) (lf 97316511015053)) (node (lf 131403519221903) (lf 864774696573861912) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053954476615417994) (lf 954868679756595264) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 1153049057083326472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118207768879239) (lf 1597480) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702591025301) (lf 112160655638556) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 1107970729612066824) (lf 14295916691) (lf 14295916691)) (node (lf 17249001711) (lf 7231916388498450808846) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 8560081973902582349860) (lf 4630683653)) (node (lf 10625756967207314849808) (lf 810727101253795856) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1548349) (lf 900815587817930792) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1044926383417786406) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479126669) (lf 3309943) (lf 9076861025044543668262) (lf 112710479126669)) (node (lf 59926672416805) (lf 9298167898639304491024) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907840344261) (lf 9298023799943902789678) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 9002641686692668473352) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365777) (lf 8265096191712208519192) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 8265060189303468556360) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880275) (lf 738667309400621068) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910025) (lf 918841538044854318) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855654) (lf 117653515862046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1107970729880502284) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 9003074035555431710734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 8560172045895129923620) (lf 10134610055)) (node (lf 125356406513826) (lf 954842291477217296) (lf 125356406513826) (lf 125356406513826)) (node (lf 16980091061) (lf 918844280247222312) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 882806692436803640) (lf 6376054815) (lf 6376054815))) (node (node (lf 81605370723237347941498886) (lf 89619861585936) (lf 9003074054247129382960) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 810731499300306968) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 7896071253637961613364) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 9002749773083725561864) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801187861) (lf 13086556190) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995961004) (lf 774704900767809564) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 963886874261880910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513980596) (lf 8560117989505461846028) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84122707067016) (lf 1008911880586788928) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968320663) (lf 1135002771930857502) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1107970730014720014) (lf 65426780905495) (lf 65426780905495)) (node (lf 3522827) (lf 8560117993903508357140) (lf 3522827) (lf 3522827)))) (node (node (node (lf 110511187370119) (lf 3293511) (lf 9002947946860493013028) (lf 110511187370119)) (node (lf 57727112241189) (lf 7084360451406527102992) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564855) (lf 14362001448) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 114359611818054) (lf 843877) (lf 843877))) (node (node (lf 26939175854089) (lf 107212048023568) (lf 936856480001867844) (lf 26939175854089)) (node (lf 34637904994319) (lf 83568118530072) (lf 34637904994319) (lf 34637904994319)) (node (lf 7047028745) (lf 9298023804341949300790) (lf 7047028745) (lf 7047028745)) (node (lf 15638249700) (lf 7674674271766769500168) (lf 15638249700) (lf 15638249700))) (node (node (lf 954862087250813074) (lf 95668450738216) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864357) (lf 8264952078723155656732) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553310987325458780586000) (lf 130852286586990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852597305) (lf 6051207674188580175886) (lf 7852597305) (lf 7852597305))) (node (node (lf 85837127663780156267462668) (lf 1008922877850550356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 12885426206) (lf 35737953542185) (lf 35737953542185)) (node (lf 712729) (lf 747682760361295894) (lf 712729) (lf 712729)) (node (lf 3162391) (lf 738672806958759958) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 747687702794911780) (lf 1335435)) (node (lf 1946361873) (lf 6346382602065745772560) (lf 1946361873) (lf 1946361873)) (node (lf 94905178124558540946620442) (lf 15033171998) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 936838892849070116) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3195235) (lf 7674674288259443916838) (lf 42334217707533)) (node (lf 3154485291) (lf 7896125277042280857616) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 11543363628) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1108015258960576620) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559503) (lf 1008895936929988632) (lf 9076861061328427384936) (lf 114910844559503)) (node (lf 105015105872015) (lf 105563317338136) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 1135012667535769664) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930401964) (lf 6051171644292049518604) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 963870386017198226) (lf 810742501865848876) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9002857885867424759972) (lf 9298113862040845713436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 698140415009931276) (lf 1744981) (lf 1744981)) (node (lf 17248936127) (lf 8560117990604973473806) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1543577607) (lf 3473717) (lf 9076590807967389319204) (lf 1543577607)) (node (lf 1351843) (lf 79170071937040) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 11677319208) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1107976778201088038) (lf 15101305037) (lf 15101305037))) (node (node (lf 918820095555379338) (lf 3375485) (lf 8707691961886615994416) (lf 918820095555379338)) (node (lf 90673421238059478307651620) (lf 6346382606463792283672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026937276696404162) (lf 112161863598126) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 7674485120582419595272) (lf 15638241445) (lf 15638241445))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 123155503644696) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 13422411848) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 8781388846397831544844) (lf 2007157) (lf 2007157))) (node (node (lf 204821) (lf 1008901984982138926) (lf 204821) (lf 204821)) (node (lf 101717107957927) (lf 783720896249823262) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 738675560569667598) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260675) (lf 6125057704176870785044) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3522881) (lf 9076680879959936892964) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 6420241635954756255760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298023808193998979228) (lf 1008916274136809512) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827031) (lf 1062950677531951160) (lf 1827031) (lf 1827031))) (node (node (lf 783705509597364358) (lf 107212047712272) (lf 1153056756349190192) (lf 783705509597364358)) (node (lf 6936768500368374268044) (lf 83568118448152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028807) (lf 109963242962996) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 7674593206973476683784) (lf 7986798631) (lf 7986798631))) (node (node (lf 83418980840614172431630340) (lf 107215269134366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105564995944592) (lf 918820090991149084) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232238784527) (lf 1135030259721961550) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 101165338624136) (lf 918844288233209928) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076626847213796245654) (lf 98961281417246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 792718756500865044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 1044916484390305812) (lf 3260685) (lf 3260685)))) (node (node (node (lf 109960827576454) (lf 3539279) (lf 8781695104366632828964) (lf 109960827576454)) (node (lf 31338833174537) (lf 98965710602256) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362543153) (lf 7084333445201925619756) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 134150821412934) (lf 827427) (lf 827427))) (node (node (lf 44533509398543) (lf 10939924496) (lf 8560226106682844512324) (lf 44533509398543)) (node (lf 61026049777679) (lf 10200875032) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 116560447045686) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638233288) (lf 7674728314962298044424) (lf 15638233288) (lf 15638233288))) (node (node (lf 17044108140563) (lf 107215269134376) (lf 17044108140563) (lf 17044108140563)) (node (lf 93091568025198314593337364) (lf 7379562406379015110684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396644407632368042000) (lf 698140414741495816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007731) (lf 7231862345302922264590) (lf 1007731) (lf 1007731))) (node (node (lf 990878240020267148) (lf 1135030262339436640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543145) (lf 1008916274136809502) (lf 4362543145) (lf 4362543145)) (node (lf 696393) (lf 85222218055702) (lf 696393) (lf 696393)) (node (lf 3473693) (lf 8781388851895389683734) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3178785) (lf 882787995034877974) (lf 90117)) (node (lf 86441664369572064459407374) (lf 6346364587667236257808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719513) (lf 13690830878) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792315561036808216) (lf 1098963531296833558) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 9597722763) (lf 3391829) (lf 9003074047650059616292) (lf 9597722763)) (node (lf 57727649128485) (lf 7379562399781945344016) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115557171377) (lf 100067101294636) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 1071971070926241872) (lf 1990885) (lf 1990885))) (node (node (lf 5435957261) (lf 89620398456856) (lf 9076861041537218084932) (lf 5435957261)) (node (lf 91277957943850287122137102) (lf 783709903281045528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 127557309112456) (lf 7896107289032050409536) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040943787) (lf 1044909887320539144) (lf 16040943787) (lf 16040943787))) (node (node (lf 84022336846697872777953286) (lf 10939383848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025331) (lf 105563585773596) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 882790748243132424) (lf 123159329734856) (lf 123159329734856)) (node (lf 14020088513050138345532) (lf 8781388847497343172622) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 9002758795676143108132) (lf 1409359877)) (node (lf 6510092317) (lf 702640711941718032) (lf 6510092317) (lf 6510092317)) (node (lf 1564851) (lf 864785690750451752) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1107975678689460260) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000834017453136398098436) (lf 3162479) (lf 882796791127900198) (lf 81000834017453136398098436)) (node (lf 15771984011) (lf 1134986279256702992) (lf 15771984011) (lf 15771984011)) (node (lf 46734412161093) (lf 9298167914032467279916) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 6051162634893771505672) (lf 7047258181) (lf 7047258181))) (node (node (lf 792713258540826760) (lf 89620666892316) (lf 1153052362329145452) (lf 792713258540826760)) (node (lf 8781442908838841073806) (lf 7822338305145354944536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 117660629778496) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 8707502790911056789516) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677910037) (lf 107213927071788) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 95660598951966) (lf 1499191) (lf 1499191)) (node (lf 5704818709) (lf 882790748511567884) (lf 5704818709) (lf 5704818709)) (node (lf 135255903944894) (lf 1044913185855422478) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 8560118002699601379364) (lf 4764852231)) (node (lf 29140078370853) (lf 1134986279256309776) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107741) (lf 1008906378532012072) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 936845489918836784) (lf 14832803997) (lf 14832803997))) (node (node (lf 25840603766799) (lf 3506557) (lf 1044931877553094704) (lf 25840603766799)) (node (lf 97318390292645) (lf 7822122132363240767512) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 1135002771931119662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 6789068426640514777096) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 864776894657314844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793800333) (lf 13690847308) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664576213) (lf 6789194529629104635916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 466969) (lf 1008905283517022260) (lf 466969) (lf 466969)) (node (lf 101717107859607) (lf 11543085086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 85221681184782) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 7674584206371291693076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760533807327459983364) (lf 3260741) (lf 1071946878650204196) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 94567664025616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228309039) (lf 117653516173352) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 936856485035114564) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95667109314694) (lf 810737552788455440) (lf 1044936275599605816) (lf 95667109314694)) (node (lf 8707709976289488437388) (lf 1134990677302820888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 117659824472116) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 6789194527430081380360) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 117660831105054) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 9298167936022699835476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 8781587004781436207116) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 13690830883) (lf 1269907) (lf 1269907)) (node (lf 31339772813353) (lf 954863182198259742) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839167561) (lf 1044920335634071572) (lf 5839167561) (lf 5839167561)) (node (lf 3244303) (lf 9076861015148939018260) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 8560226081394077073430) (lf 155659)) (node (lf 6509813789) (lf 684626313432203280) (lf 6509813789) (lf 6509813789)) (node (lf 101717040857240) (lf 138546787237918) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827037) (lf 747687706351681572) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3391835) (lf 9076897052742051069988) (lf 13624270987)) (node (lf 31339370061833) (lf 105562780467216) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194305118384) (lf 7527172396562072010796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 1071984265065775208) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398537) (lf 774708756306296856) (lf 1099005860212703302) (lf 44533509398537)) (node (lf 97318524477583) (lf 98966247473176) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 918839882334961728) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1153035862943596552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834835) (lf 123156241842216) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859493557) (lf 109961632350236) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008921229187940496) (lf 1062934733338279944) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153060609204125884) (lf 6494001589552452780046) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 7231916400593078714404) (lf 2483134469)) (node (lf 6510092305) (lf 79167521800208) (lf 6510092305) (lf 6510092305)) (node (lf 1466523) (lf 1008900880973791272) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 882796796832153638) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049483) (lf 3342703) (lf 8707908129171172032550) (lf 95118293049483)) (node (lf 59926403964965) (lf 8265105194513416765456) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115941660810297348) (lf 864786791201767470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 7674476113383164837896) (lf 7315693605) (lf 7315693605))) (node (node (lf 936845489248256136) (lf 774708756574732316) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1450033) (lf 1008889885857792024) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 138551351017536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986913395) (lf 6493992581253686394892) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410071) (lf 11544059948) (lf 3825410071) (lf 3825410071)) (node (lf 30239992635415) (lf 109955994943518) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 1062934733606715404) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224555201) (lf 8707908115977032499214) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 9076626836764408348708) (lf 9597689991)) (node (lf 98967590576290) (lf 900799095143464976) (lf 98967590576290) (lf 98967590576290)) (node (lf 16980123837) (lf 963875879145439272) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1098975076504469552) (lf 1826911) (lf 1826911))) (node (node (lf 43433863667727) (lf 734172510832263184) (lf 8707908134668730171440) (lf 43433863667727)) (node (lf 103915728511141) (lf 9297861658262689251352) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 100067638165556) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 7674584199774221926408) (lf 7449944167) (lf 7449944167))) (node (node (lf 29139004497941) (lf 13087506460) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783057) (lf 1008892084880654364) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707800064226900869260) (lf 123158993305676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664330421) (lf 8707655913298387664908) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094462601) (lf 107215269249088) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418983) (lf 963865983540641822) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839052823) (lf 1071941932995690510) (lf 5839052823) (lf 5839052823)) (node (lf 3293449) (lf 9002758786880050085908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014209028) (lf 3211591) (lf 8560226089090658467876) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 7895990169053459496976) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575599) (lf 14227767336) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 1098986071620747332) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 26939175854093) (lf 900827137522073616) (lf 9003074058645175894072) (lf 26939175854093)) (node (lf 34637904994343) (lf 864774695634141208) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047094345) (lf 864791189248278582) (lf 7047094345) (lf 7047094345)) (node (lf 7047028777) (lf 8707655911099364409352) (lf 7047028777) (lf 7047028777))) (node (node (lf 117110136348821) (lf 1597470) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 95667980976156) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 138553498501216) (lf 44535523155985) (lf 44535523155985)) (node (lf 974953) (lf 9003074034455920082956) (lf 974953) (lf 974953))) (node (node (lf 4093878285) (lf 123158389325902) (lf 4093878285) (lf 4093878285)) (node (lf 4362543159) (lf 105558351282206) (lf 4362543159) (lf 4362543159)) (node (lf 794711) (lf 738672804676984854) (lf 794711) (lf 794711)) (node (lf 3178773) (lf 6493992586751244533782) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 6494001601647080685604) (lf 1335431)) (node (lf 4362330129) (lf 83572547584016) (lf 4362330129) (lf 4362330129)) (node (lf 516147) (lf 1135023662652096542) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 828752501791981604) (lf 1827027) (lf 1827027))) (node (node (lf 24740957888523) (lf 3318163) (lf 8707655927592038826022) (lf 24740957888523)) (node (lf 89464347826474012186542088) (lf 8265042144118633463824) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1153027620096901296) (lf 7822338316140471222316) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 1099008061853302892) (lf 1925315) (lf 1925315))) (node (node (lf 114908697059469) (lf 918841536568459288) (lf 9003056057440805912656) (lf 114908697059469)) (node (lf 96218744414351) (lf 7822284261949826400280) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 963875879145553984) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 9003074032256896827400) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118209782161559) (lf 138549404860456) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 1008892084881047580) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 140747891343368) (lf 14430134419) (lf 14430134419)) (node (lf 17249001695) (lf 8560081961807954444302) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 8707655926492527198244) (lf 4630814725)) (node (lf 10625756967207180632080) (lf 819734300642754576) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 4362575925) (lf 95662746484776) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1062940781927301158) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552868493) (lf 3449251) (lf 1153051258119880742) (lf 112711552868493)) (node (lf 59926672416781) (lf 138548129792016) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 900815588220796974) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 6051171642093026263048) (lf 15906709733) (lf 15906709733))) (node (node (lf 5570207763) (lf 878307490923020316) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622121) (lf 116558433779736) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082829) (lf 112163608428616) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880243) (lf 7674584201973245181964) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410071) (lf 95668451000366) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 123151745089566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 140747891376140) (lf 134705007206549) (lf 134705007206549)) (node (lf 3195139) (lf 9076861011850404134926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 8707745998485074772004) (lf 11208351879)) (node (lf 1368103) (lf 963849490866176016) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 109956397858856) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 101165472202808) (lf 6375989279) (lf 6375989279))) (node (node (lf 81605370723245044590043142) (lf 79169333739536) (lf 9076861030542101807152) (lf 81605370723245044590043142)) (node (lf 130304007577741) (lf 819738698689265688) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416071) (lf 8265006135112823734324) (lf 5436416071) (lf 5436416071)) (node (lf 7449927751) (lf 1153011673687425032) (lf 7449927751) (lf 7449927751))) (node (node (lf 83417800140907063963435012) (lf 107213926793246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318457409680) (lf 783712100156768284) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232238784583) (lf 14227767374) (lf 52232238784583) (lf 52232238784583)) (node (lf 1135041812513849524) (lf 8707691942095406694412) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101165338640532) (lf 1008913531800387648) (lf 101165338640532) (lf 101165338640532)) (node (lf 7010591510958326464662) (lf 819754091852234782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 698140415546802196) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178765) (lf 8707691946493453205524) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187435657) (lf 3342663) (lf 9076734923155465437220) (lf 110511187435657)) (node (lf 31339370061863) (lf 7527082309176361648144) (lf 31339370061863) (lf 31339370061863)) (node (lf 1564847) (lf 15033172008) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 127553751547974) (lf 876645) (lf 876645))) (node (node (lf 44531361898505) (lf 963849490866135056) (lf 1044942872669372484) (lf 44531361898505)) (node (lf 61026184060943) (lf 954846689523728408) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 109963377180726) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 8560117987306438590472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087519248530) (lf 107214061027368) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396576851988690042896) (lf 698134917183275016) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958521) (lf 6125057700878335901710) (lf 958521) (lf 958521))) (node (node (lf 103914386137229) (lf 1135023665269669972) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543157) (lf 1135012667535654942) (lf 4362543157) (lf 4362543157)) (node (lf 6510256201) (lf 792718756635082774) (lf 6510256201) (lf 6510256201)) (node (lf 3211543) (lf 7674584207470803320854) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 7674593222366639472676) (lf 1597579)) (node (lf 4362313753) (lf 6420169578360718196752) (lf 4362313753) (lf 4362313753)) (node (lf 1564861) (lf 1135030259721961502) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1044925283906158628) (lf 1728667) (lf 1728667))) (node (node (lf 42334217805837) (lf 3178857) (lf 8560118003799113007142) (lf 42334217805837)) (node (lf 11745468587) (lf 112159850332176) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 116559775957036) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1099009161364930670) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316510998665) (lf 1008913529116033048) (lf 1153051262549065832) (lf 97316510998665)) (node (lf 131404458746023) (lf 9298023787849274884120) (lf 131404458746023) (lf 131404458746023)) (node (lf 51132727140421) (lf 7896161332227578953792) (lf 51132727140421) (lf 51132727140421)) (node (lf 1135037413527748780) (lf 6493893502061884063756) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7896026202252887867526) (lf 900814494413422636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 117658213859356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933445) (lf 738675560435449868) (lf 5704933445) (lf 5704933445)) (node (lf 140753999085790) (lf 1153022669206519822) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 1153018272636338212) (lf 2617319431)) (node (lf 1368227) (lf 954842291477135376) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 954862082686615592) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 140748629696550) (lf 16980386013) (lf 16980386013))) (node (node (lf 918828891648401546) (lf 3391869) (lf 9002839867066505691184) (lf 918828891648401546)) (node (lf 90673421184014633310388236) (lf 7084252369413516525592) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1026937276964839618) (lf 954858784151945262) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443613413) (lf 8559928836122088685576) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013707411) (lf 89620667285532) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 138548666662936) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724033677) (lf 116561655005256) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 9002749775282748817420) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 11678277678) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669491) (lf 810742494416699422) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 747682759824424974) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326211) (lf 6493992585651732906004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541129293831) (lf 3547567) (lf 1153029267752779812) (lf 22541129293831)) (node (lf 88859811120682653817520134) (lf 6641602564839673528336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 13422362664) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1071957876786708536) (lf 1843297) (lf 1843297))) (node (node (lf 79174434898054) (lf 774708755769425936) (lf 882806686732550200) (lf 79174434898054)) (node (lf 8707709976289488486564) (lf 954846689523646488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899528713) (lf 112162266251316) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 8560036922513145774088) (lf 6912794663) (lf 6912794663))) (node (node (lf 83418980840616371656237060) (lf 112163272884254) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 85767141785628) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 16912449614) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986667575) (lf 1044912086343794700) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 954862082686615582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254360342678) (lf 828747553519894548) (lf 135254360342678) (lf 135254360342678)) (node (lf 3293453) (lf 8707908119275567382548) (lf 3293453) (lf 3293453)))) (node (node (node (lf 109961364447366) (lf 3178833) (lf 9003056033251550101540) (lf 109961364447366)) (node (lf 57728185999399) (lf 9297969740255699828752) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806208975238779568176) (lf 783720898397323308) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 135250333057094) (lf 843811) (lf 843811))) (node (node (lf 1140957193) (lf 13087408144) (lf 8707908145663846449220) (lf 1140957193)) (node (lf 91276186993368266130636814) (lf 7084324427007554584600) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127557309112516) (lf 117659958689846) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976939) (lf 8560172030501967134728) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 109962102112296) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568007182266614972436) (lf 7527136358968959959068) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709085556937) (lf 738675560167014408) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007723) (lf 738668408912248846) (lf 1007723) (lf 1007723))) (node (node (lf 990895282651873428) (lf 16912769148) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825541145) (lf 13422362654) (lf 3825541145) (lf 3825541145)) (node (lf 696345) (lf 936833944711200790) (lf 696345) (lf 696345)) (node (lf 3490077) (lf 9002749780780306956310) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 8560172038198548529174) (lf 155653)) (node (lf 2080612377) (lf 6420151563962208682000) (lf 2080612377) (lf 2080612377)) (node (lf 106115288703129) (lf 117653516173342) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1107970730551590934) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 3178841) (lf 9076861023945032040484) (lf 11476770955)) (node (lf 31338833158153) (lf 864770298527350800) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728441) (lf 8265006130714777223212) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 1098992668690514000) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398541) (lf 107212584501272) (lf 1044949469739221062) (lf 44533509398541)) (node (lf 97318524510375) (lf 95667712540696) (lf 97318524510375) (lf 97318524510375)) (node (lf 1044949476249731208) (lf 8265042170506912530496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 1062924286098456584) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517438318590189256710) (lf 13086867496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 900805692616146972) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912656949392) (lf 85221278531592) (lf 114912656949392) (lf 114912656949392)) (node (lf 114852565098911132447113276) (lf 9002749776382260445198) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 9076545771971115532324) (lf 2483101701)) (node (lf 4362280977) (lf 7895909104260166680592) (lf 4362280977) (lf 4362280977)) (node (lf 1564843) (lf 900814488306286632) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 140748495478820) (lf 6510321741) (lf 6510321741))) (node (node (lf 86321394720907) (lf 3244399) (lf 936839987327451174) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 8265096187314162008080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 98967723868206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 6124949611188743929864) (lf 7047258149) (lf 7047258149))) (node (node (lf 936828446616682632) (lf 107212852936732) (lf 9076897092324469669996) (lf 936828446616682632)) (node (lf 8781505959783715651726) (lf 112160387203096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 9298122889031309770816) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 1152999579327774732) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 963864889196724268) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772796967) (lf 98959536488478) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433429) (lf 85221546967052) (lf 7852433429) (lf 7852433429)) (node (lf 17249050849) (lf 8560226076996030562318) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617434119) (lf 3211577) (lf 8707691955289546227748) (lf 2617434119)) (node (lf 88253503491431971867082756) (lf 774698303698042896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559221) (lf 900825483422728232) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 1044931880975925296) (lf 16980353229) (lf 16980353229))) (node (node (lf 43432789811215) (lf 3539325) (lf 1062946276331012144) (lf 43432789811215)) (node (lf 97318390292621) (lf 7895909108658213191704) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681310224) (lf 900805692213149724) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576181) (lf 792710504929165324) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410057) (lf 12080930868) (lf 3825410057) (lf 3825410057)) (node (lf 135802102669479) (lf 864786790262095902) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 936833944174329870) (lf 5839151175) (lf 5839151175)) (node (lf 3211529) (lf 8560027921910960783380) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 1098968476817080356) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 7084333429808762830864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228309023) (lf 639016) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 1044942876092203076) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1187857) (lf 864780748316999696) (lf 8707908139066776682552) (lf 1187857)) (node (lf 1433647) (lf 774702701744554008) (lf 1433647) (lf 1433647)) (node (lf 7047028805) (lf 123157382692916) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 792708305905909768) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 123156241842206) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 138552693194836) (lf 1712209) (lf 1712209)) (node (lf 1112522164304265398) (lf 8707908114877520871436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 13691543628) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 963870381587218462) (lf 31339772813337) (lf 31339772813337)) (node (lf 712789) (lf 1062934734143586324) (lf 712789) (lf 712789)) (node (lf 3260687) (lf 1153051256911921172) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 8707908120375079010326) (lf 77978150488493595035746308)) (node (lf 2080579601) (lf 7822104113566684741648) (lf 2080579601) (lf 2080579601)) (node (lf 105565532897432) (lf 963886874261880862) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810643) (lf 792723697592205339) (lf 1810643) (lf 1810643))) (node (node (lf 13624500363) (lf 3473755) (lf 1153055656032239652) (lf 13624500363)) (node (lf 57728186064937) (lf 9298023783451228373008) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027620231151800) (lf 7896107278036934131756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1099005862830047336) (lf 1892547) (lf 1892547))) (node (node (lf 5436219409) (lf 810737553325326360) (lf 140753058463814) (lf 5436219409)) (node (lf 131403519221927) (lf 100065759117336) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 8707908112678497615880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118207768879251) (lf 123158389325864) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 7822338307344378200092) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1071941932593037320) (lf 5839167571) (lf 5839167571)) (node (lf 1153060608667254972) (lf 6789149494732342476814) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 792723699068698660) (lf 4630618117)) (node (lf 10625612833327407104016) (lf 774698303697960976) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1400987) (lf 11543085096) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 91269867552806) (lf 8389369941) (lf 8389369941))) (node (node (lf 112710479093899) (lf 3482023) (lf 9003056034351061729318) (lf 112710479093899)) (node (lf 59926403964941) (lf 117657408552976) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115943859833552900) (lf 7822284274044454305838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 8559919828922833928200) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248239752) (lf 878296495806578716) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 26941189365801) (lf 10201186328) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939109294114947084) (lf 918844280381472840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 6789140486433576091660) (lf 16577896691) (lf 16577896691))) (node (node (lf 204823) (lf 13087637548) (lf 204823) (lf 204823)) (node (lf 65424633159703) (lf 5234819102) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 1071941932861472780) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304157438144) (lf 9003056021156922195982) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 882795691616272420) (lf 10134560903)) (node (lf 1026919682631049378) (lf 918813493921382416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058221) (lf 1008911876090232872) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 1107982275759226928) (lf 6510338079) (lf 6510338079))) (node (node (lf 81604190059559036492267526) (lf 878287698908119056) (lf 9076843016143592292400) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 83565568311320) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 864790089736650804) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190542357) (lf 1134996726765027356) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 10469228572) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 134705544077493) (lf 9002803818478277361676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094446217) (lf 954870336271843392) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418967) (lf 1008901980485435422) (lf 135801968418967) (lf 135801968418967)) (node (lf 7986667543) (lf 1098963530759962638) (lf 7986667543) (lf 7986667543)) (node (lf 3326217) (lf 8560081965106489327636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 84122371432583) (lf 3227975) (lf 8707800041680603316260) (lf 84122371432583)) (node (lf 31338833174565) (lf 95667175669776) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581247) (lf 1135023662652096552) (lf 1581247) (lf 1581247)) (node (lf 140752589668560) (lf 1107993270875504708) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 44531361898509) (lf 918841536031588368) (lf 9076861034940148318264) (lf 44531361898509)) (node (lf 26941189316623) (lf 900803493189976088) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416009) (lf 7822284278442500816950) (lf 5436416009) (lf 5436416009)) (node (lf 13282128667113555558440) (lf 9002803816279254106120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 810733705035423890) (lf 94568939094056) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 29140480991253) (lf 7527082315773431414812) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 90170356359204) (lf 53331750395977) (lf 53331750395977)) (node (lf 974905) (lf 9076861010750892507148) (lf 974905) (lf 974905))) (node (node (lf 6241361933) (lf 1335374) (lf 6241361933) (lf 6241361933)) (node (lf 3825655849) (lf 954868679756480542) (lf 3825655849) (lf 3825655849)) (node (lf 6510272537) (lf 738675561106538518) (lf 6510272537) (lf 6510272537)) (node (lf 3195157) (lf 6789140491931134230550) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 6789149506826970382372) (lf 1597575)) (node (lf 6509813777) (lf 702640708720492560) (lf 6509813777) (lf 6509813777)) (node (lf 516139) (lf 14362001438) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 882795697320525860) (lf 1827019) (lf 1827019))) (node (node (lf 24740957921293) (lf 3514795) (lf 9002803832771928522790) (lf 24740957921293)) (node (lf 89464347826477860678565896) (lf 109960827043856) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1597507) (lf 112161729380396) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1108015258624950299) (lf 1925283) (lf 1925283))) (node (node (lf 97316511015049) (lf 954852741401444376) (lf 8781713142954398154832) (lf 97316511015049)) (node (lf 131403384971431) (lf 7896071238244798824472) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921925) (lf 1008911876090347584) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135037413930598572) (lf 9076861008551869251592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 819738705199775878) (lf 783720904101576748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702322458773) (lf 10469621788) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 698136016963354636) (lf 16309182611) (lf 16309182611)) (node (lf 17249001663) (lf 8707655914397899292686) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1105927) (lf 3391797) (lf 8781442902787499622436) (lf 1105927)) (node (lf 303139) (lf 864770297587548176) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 963865983540641832) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 1071947981182058534) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552966797) (lf 3187075) (lf 828759093157494832) (lf 112711552966797)) (node (lf 59926403915789) (lf 702645106767003672) (lf 59926403915789) (lf 59926403915789)) (node (lf 954875284611965122) (lf 109962840309806) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16443580645) (lf 6124958618387998687240) (lf 16443580645) (lf 16443580645))) (node (node (lf 3422740499) (lf 900809546141335580) (lf 3422740499) (lf 3422740499)) (node (lf 26941189333009) (lf 8265105198911463276568) (lf 26941189333009) (lf 26941189333009)) (node (lf 130305886871749) (lf 963880277192065096) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 8560027917512914272268) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677893641) (lf 107214061289518) (lf 1677893641) (lf 1677893641)) (node (lf 93696104703966975552176150) (lf 327710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 698139315632504846) (lf 134704470204565) (lf 134704470204565)) (node (lf 3219847) (lf 1153051256509267982) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 8781532974780047196196) (lf 11208417415)) (node (lf 30239724216359) (lf 1008885487810969616) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091053) (lf 954873077803057192) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 936849887965347896) (lf 15101321431) (lf 15101321431))) (node (node (lf 96216999387275) (lf 107212047630352) (lf 9076897059339120836656) (lf 96216999387275)) (node (lf 103915460010125) (lf 864774695634059288) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 105565196386356) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 6494001586253917896712) (lf 7449927719) (lf 7449927719))) (node (node (lf 83418980732527781374738436) (lf 98966985670686) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 810733698323644444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61028331806791) (lf 1008923970718318670) (lf 61028331806791) (lf 61028331806791)) (node (lf 1103514964915290292) (lf 1153022669072302092) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 828746454143238280) (lf 12886237248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 864790088797028382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830145746) (lf 738675560972320788) (lf 135254830145746) (lf 135254830145746)) (node (lf 3195149) (lf 882786895523250196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 83572548509830) (lf 3457357) (lf 1153035864822644772) (lf 83572548509830)) (node (lf 26940786663433) (lf 7822230214356251344912) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 1135030259721961512) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 129752774836294) (lf 942181) (lf 942181))) (node (node (lf 3288473615) (lf 1008895936393117712) (lf 1062957271447289924) (lf 3288473615)) (node (lf 25841409253391) (lf 963853888912687128) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 112162400469046) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 8707691939896383438856) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087519273109) (lf 98966985670696) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 64324987297813) (lf 9297969746852769595420) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632502292496) (lf 698136016694919176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 860217) (lf 6493992582353198022670) (lf 860217) (lf 860217))) (node (node (lf 121506572181645) (lf 15033720928) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339638497305) (lf 109956397858846) (lf 31339638497305) (lf 31339638497305)) (node (lf 794709) (lf 828747553654112278) (lf 794709) (lf 794709)) (node (lf 3277079) (lf 8560027923010472411158) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 8560036937906308562980) (lf 1335443)) (node (lf 6509797401) (lf 6641530507245635469328) (lf 6509797401) (lf 6509797401)) (node (lf 1548467) (lf 16912449566) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1062939682415673380) (lf 1663131) (lf 1663131))) (node (node (lf 80999653353768227677749252) (lf 3211625) (lf 8707691956389057855526) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 963849490866487312) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 9298113870836938735660) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1108016360619688046) (lf 1876069) (lf 1876069))) (node (node (lf 114908697043081) (lf 10939990040) (lf 9076897090125446414440) (lf 114908697043081)) (node (lf 131403384938639) (lf 900803493592891416) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 8265096213702441074752) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 6789041407241773760524) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198214) (lf 918828892922937388) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 747682759690207244) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753999085758) (lf 882783596988366862) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 7231952429390097743908) (lf 4764803079)) (node (lf 1400995) (lf 963849490866094096) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 1008905279020367912) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 828759098861748272) (lf 15101304989) (lf 15101304989))) (node (node (lf 918828892453707914) (lf 3416479) (lf 9076626843361478115376) (lf 918828892453707914)) (node (lf 90673421238059478307651596) (lf 7379400274593406222360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47834058006599) (lf 963865983540903982) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 8707502788712033533960) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013723795) (lf 107212853329948) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 85764591566876) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301325) (lf 8265105225299742343240) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389566517) (lf 9076536751577721241612) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677893641) (lf 900818892459933748) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091751) (lf 864785690750451742) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 792718756098211854) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3350935) (lf 6789140490831622602772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 936838887815823396) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 7084324422609508073488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 112155421147176) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 1098979474550980664) (lf 794719) (lf 794719))) (node (node (lf 783705509597364358) (lf 774698305241579536) (lf 7674728341350577111096) (lf 783705509597364358)) (node (lf 8707655931444491223180) (lf 963853888912605208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 12080234548) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 8707610875103090622472) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657363) (lf 10939383838) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 954848888546983964) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556295) (lf 8265105231896812109908) (lf 61028197556295) (lf 61028197556295)) (node (lf 13798700558169410289718) (lf 1062926485121712140) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 237595) (lf 112155421147171) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 1008905279020367902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830145686) (lf 882790749048438804) (lf 135254830145686) (lf 135254830145686)) (node (lf 3326221) (lf 9003056024455457079316) (lf 3326221) (lf 3326221)))) (node (node (node (lf 109961364504713) (lf 3211601) (lf 9076843009546522525732) (lf 109961364504713)) (node (lf 57727112241161) (lf 819734302253563920) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 95669054717996) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 17181139014) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175837705) (lf 1134996725959720976) (lf 9003056050843736145988) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 7527046284777389129752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114362699776136) (lf 123157516910646) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371475) (lf 109964249595944) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593222676) (lf 864776895597117468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912724066449) (lf 747682759421771784) (lf 114912724066449) (lf 114912724066449)) (node (lf 2072701) (lf 7674584203072756809742) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873420) (lf 5756068777307456864272) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 94298575369917379513745432) (lf 954875276826345502) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 794697) (lf 1044920335768289302) (lf 794697) (lf 794697)) (node (lf 3522845) (lf 9076536757075279380502) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 936831191234428950) (lf 286725)) (node (lf 2080612369) (lf 7084234350616960499728) (lf 2080612369) (lf 2080612369)) (node (lf 105565532897460) (lf 123151745400862) (lf 105565532897460) (lf 105565532897460)) (node (lf 761883) (lf 140747891458070) (lf 761883) (lf 761883))) (node (node (lf 13624254603) (lf 3277145) (lf 1153051257985663012) (lf 13624254603)) (node (lf 57728185999397) (lf 7822284257551779889168) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728433) (lf 105564659515436) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876131) (lf 1107999867945271376) (lf 1876131) (lf 1876131))) (node (node (lf 3288473609) (lf 89620398538776) (lf 140751447654470) (lf 3288473609)) (node (lf 97318524510351) (lf 7084360455804573614104) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302231115) (lf 109964048269376) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469458493610) (lf 140746615734280) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84023517546404981246148614) (lf 116559171977256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 7896107269240841109532) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734800) (lf 936833943771676680) (lf 123159329734800) (lf 123159329734800)) (node (lf 141304224719085) (lf 9076536752677232869390) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 1153012775078117412) (lf 4630585349)) (node (lf 6509764625) (lf 8264843985735028801552) (lf 6509764625) (lf 6509764625)) (node (lf 1564827) (lf 918828887084204072) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 792724804284579878) (lf 8389402717) (lf 8389402717))) (node (node (lf 95117487743115) (lf 3285391) (lf 1044926379994955814) (lf 95117487743115)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 819750794927980590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 6493884492663606050824) (lf 7852630117) (lf 7852630117))) (node (node (lf 7674638247921714299016) (lf 89620666974236) (lf 1153055660864077932) (lf 7674638247921714299016)) (node (lf 8781505959783715618958) (lf 954846689524039704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 123158187999296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 6051207673089068548108) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910037) (lf 963877534184423468) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 100059182333982) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 936833944040112140) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249050817) (lf 8707800029585975410702) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 8781478931584518651940) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 783705503087001616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 105558351282216) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 1062946279485440048) (lf 14832738461) (lf 14832738461))) (node (node (lf 43433863553039) (lf 3383707) (lf 1098975073886847024) (lf 43433863553039)) (node (lf 95119232770189) (lf 8264843990133075312664) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821735768159698950) (lf 9298167915131978907694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 6493992579054663139336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944596496403) (lf 1008913529384468508) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783085) (lf 85767141703708) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 116561923440716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664461525) (lf 7674638245168773726220) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84122774184073) (lf 1135006073083625524) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 95662746484766) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054855) (lf 1044920335231418382) (lf 6376054855) (lf 6376054855)) (node (lf 3227913) (lf 8707601874500905631764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 1107975676206039076) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 783705505234534416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4228243487) (lf 963886874261880872) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 1062957274601717828) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9346855575561) (lf 878307490117713936) (lf 9003056044246666379320) (lf 9346855575561)) (node (lf 26941189349415) (lf 783709901133512728) (lf 26941189349415) (lf 26941189349415)) (node (lf 4899512329) (lf 9298167918430513791028) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 7674638242969750470664) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 123158389325854) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308953267) (lf 7084333436405832597532) (lf 16308953267) (lf 16308953267)) (node (lf 44535523156041) (lf 123159664394326) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913385) (lf 9003056020057410568204) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286173) (lf 117653516173347) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 12214255646) (lf 3825655861) (lf 3825655861)) (node (lf 5839167513) (lf 1071941933398343700) (lf 5839167513) (lf 5839167513)) (node (lf 3293455) (lf 1153055654958497812) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 9076861016248450646038) (lf 1138823)) (node (lf 4362330137) (lf 7895891089861657165840) (lf 4362330137) (lf 4362330137)) (node (lf 105565532881048) (lf 1008922871206674462) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810635) (lf 792723704772952100) (lf 1810635) (lf 1810635))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 6789194543922755797030) (lf 7453250302387237781643)) (node (lf 57727649128457) (lf 900799095546380304) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231151792) (lf 109962706092076) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1108013062084804712) (lf 1892515) (lf 1892515))) (node (node (lf 79724190736521) (lf 864780748853870616) (lf 1108015258624950342) (lf 79724190736521)) (node (lf 105015240155279) (lf 7379562404179991855128) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772246155) (lf 9298077853035035983936) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 9003056017858387312648) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834823) (lf 1335336) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702591025317) (lf 8265060165114212745244) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1098963530357309448) (lf 14430150867) (lf 14430150867)) (node (lf 1139544861982818492) (lf 6789194530728616263694) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 10625756948515482959888) (lf 783705503086919696) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 855787295240175770) (lf 864786790262095912) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820701) (lf 936839992360697894) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293082253) (lf 3252619) (lf 1153049059096592422) (lf 95118293082253)) (node (lf 26941055082509) (lf 123154966773776) (lf 26941055082509) (lf 26941055082509)) (node (lf 117111747322053) (lf 105564793733166) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 8707493781512778776584) (lf 7852564517) (lf 7852564517))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 7896161310237346398232) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 7896125307828606435400) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301641) (lf 1135001675037114412) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 116553870016542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 1098963530625744908) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162371) (lf 1153049057485979662) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 7674728330355460833316) (lf 11208302727)) (node (lf 125355869642914) (lf 79170072018960) (lf 125355869642914) (lf 125355869642914)) (node (lf 12685058205) (lf 12885426216) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 140749300785200) (lf 6376054863) (lf 6376054863))) (node (node (lf 81605370651179753903570950) (lf 79167186255888) (lf 1153049059767681072) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 774702701744472088) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 7822284277342989189172) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 10939072542) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446912544912) (lf 1134992876326076444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513980628) (lf 7674674273965792755724) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 828746454143238280) (lf 963877535526600768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322663) (lf 11677319198) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 1098956382659313678) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490059) (lf 9002803822876323872788) (lf 3490059) (lf 3490059)))) (node (node (node (lf 110510650499207) (lf 3260743) (lf 8781587017975575740452) (lf 110510650499207)) (node (lf 22542605918217) (lf 9297942718657935556624) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292335) (lf 1008923970718318632) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652176) (lf 140750642962500) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1140973577) (lf 89619861979152) (lf 9076897063737167347768) (lf 1140973577)) (node (lf 61026184060967) (lf 918817891967893528) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 1153018270757289992) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954848893111279762) (lf 107213926793256) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 31339638464533) (lf 7822230220953321111580) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632502292552) (lf 129752774959212) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958569) (lf 6051198666989325418510) (lf 958569) (lf 958569))) (node (node (lf 33537050976269) (lf 963886874261880867) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825655833) (lf 1008911876090232862) (lf 3825655833) (lf 3825655833)) (node (lf 712777) (lf 738672810515529750) (lf 712777) (lf 712777)) (node (lf 3277077) (lf 7231862349700968775702) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 7231871364596804927524) (lf 1204363)) (node (lf 6510092319) (lf 702640709391581200) (lf 6510092319) (lf 6510092319)) (node (lf 417835) (lf 1135024762163740702) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 90170355925028) (lf 1826971) (lf 1826971))) (node (node (lf 42333143965709) (lf 3162467) (lf 1153018272770555942) (lf 42333143965709)) (node (lf 1400875) (lf 918813494055895056) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 963864884029276204) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1108015261108060268) (lf 1990851) (lf 1990851))) (node (node (lf 114908697059465) (lf 954870333587488792) (lf 9076861048134287851600) (lf 114908697059465)) (node (lf 131403384971407) (lf 8265006119719660945432) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921869) (lf 12885540928) (lf 44535388921869) (lf 44535388921869)) (node (lf 1067481769849749676) (lf 9003083039456151584776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963853893275631750) (lf 878297596391964716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 116558702215196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 698139315498287116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248936159) (lf 9002803819577788989454) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 9002803831672416895012) (lf 1006706695)) (node (lf 319523) (lf 900799095143383056) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 1008901980485435432) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 1098969578946330662) (lf 15101305045) (lf 15101305045))) (node (node (lf 774704907479523466) (lf 3219847) (lf 8560118009296671146032) (lf 774704907479523466)) (node (lf 90671650296583557193433100) (lf 702645107438092312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026932878649893058) (lf 918829986730311726) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241477) (lf 6493893499862860808200) (lf 15638241477) (lf 15638241477))) (node (node (lf 5570224147) (lf 900827138327379996) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622097) (lf 117657945423896) (lf 35737416622097) (lf 35737416622097)) (node (lf 112713566560397) (lf 1008916274136858696) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019665060905138) (lf 8707601870102859120652) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 3825410069) (lf 954870335063883822) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407757334) (lf 138546786926622) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 698140415144149006) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 6051207677487115059220) (lf 3227907) (lf 3227907)))) (node (node (node (lf 747680011046158471) (lf 3408193) (lf 9002893903664964468772) (lf 747680011046158471)) (node (lf 88858040197222780681601030) (lf 9664004112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091037) (lf 963880277192015912) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 1044936279022436408) (lf 1843423) (lf 1843423))) (node (node (lf 96216999387271) (lf 89619861667856) (lf 1153055656837546032) (lf 96216999387271)) (node (lf 130303739076749) (lf 900803493189894168) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 9298023803242437673012) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663))) (node (node (lf 83418980840616371656237074) (lf 105564055535646) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105564995960976) (lf 900805692213231644) (lf 105564995960976) (lf 105564995960976)) (node (lf 44535523106831) (lf 15033172046) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135041811574325428) (lf 882782497476739084) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 101165338640520) (lf 13087801408) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361651925142) (lf 918833285130780702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060220809366) (lf 747682760227078164) (lf 122060220809366) (lf 122060220809366)) (node (lf 3244301) (lf 8560172037099036901396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900803498022609030) (lf 3490125) (lf 8707908128071660404772) (lf 900803498022609030)) (node (lf 57727649128487) (lf 8264952072126085890064) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362575921) (lf 16912449576) (lf 4362575921) (lf 4362575921)) (node (lf 827459) (lf 130852286480454) (lf 827459) (lf 827459))) (node (node (lf 5435957263) (lf 1008913528579162128) (lf 140750642266180) (lf 5435957263)) (node (lf 34637770711055) (lf 1008889885857480728) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 12214452278) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638249672) (lf 882780298453483528) (lf 15638249672) (lf 15638249672))) (node (node (lf 1237015) (lf 100066497314856) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 100066027552796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396644407632502259728) (lf 698139315229851656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1024123) (lf 6789140487533087719438) (lf 1024123) (lf 1024123))) (node (node (lf 846763051944411276) (lf 15033983072) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825639465) (lf 963880277192015902) (lf 3825639465) (lf 3825639465)) (node (lf 6510256153) (lf 882790749182656534) (lf 6510256153) (lf 6510256153)) (node (lf 3440925) (lf 8707601875600417259542) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 873787397950750854) (lf 3457321) (lf 8707610890496253411364) (lf 873787397950750854)) (node (lf 4362313745) (lf 7084252365015470014480) (lf 4362313745) (lf 4362313745)) (node (lf 1548459) (lf 783720896249823272) (lf 1548459) (lf 1548459)) (node (lf 999920077649821850) (lf 1071946881670430756) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 9002839861568947552294) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 1008885487811280912) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 117659287601196) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 140753461534830) (lf 7315726437) (lf 7315726437))) (node (node (lf 114910844559501) (lf 13087473688) (lf 1153055660595642472) (lf 114910844559501)) (node (lf 7010555477762724118670) (lf 7896107267041817853976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627318318) (lf 7674485122781442850828) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 963870385950048390) (lf 918841537910636588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 138548935098396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820741) (lf 792718755963994124) (lf 6241820741) (lf 6241820741)) (node (lf 140753998954686) (lf 8560172033800502018062) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 828752496087728164) (lf 1543626759)) (node (lf 1466531) (lf 1008885487810887696) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 1135006070465789992) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 882802294390292528) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453732493) (lf 3441021) (lf 882802288686039088) (lf 918828892453732493)) (node (lf 90673421238057828838834188) (lf 7526974227183351070744) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821735768226848834) (lf 1008901980485697582) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676901) (lf 9002650693891923230728) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161207443) (lf 954852741669879836) (lf 14161207443) (lf 14161207443)) (node (lf 35737416572945) (lf 774704900767727644) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323533) (lf 123158724870216) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852433461) (lf 6494001588452941152268) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 954862087988478004) (lf 3825410057) (lf 3825410057)) (node (lf 105015777091735) (lf 963864884028997662) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 828747553117241358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 1044925280483328036) (lf 40134926082057)) (node (lf 100617059360903) (lf 774698305979777040) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592303) (lf 1008918473160097832) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 140749837656120) (lf 6510321745) (lf 6510321745))) (node (node (lf 95667176464522) (lf 783715955024183312) (lf 8560172056890246201400) (lf 95667176464522)) (node (lf 8707709976289488486540) (lf 1008889885857398808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416069) (lf 8265096207105371308084) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 9002758780282980319240) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 13086867486) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282405043) (lf 963856087935942684) (lf 12282405043) (lf 12282405043)) (node (lf 61029271330887) (lf 117661971955796) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880279) (lf 8560226075896518934540) (lf 16577880279) (lf 16577880279))) (node (node (lf 253979) (lf 112161125417036) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 12080021534) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 85222083837972) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 1153049057888632852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006739467) (lf 3244369) (lf 1153049058962374692) (lf 1006739467)) (node (lf 31339370061861) (lf 7896026197850478526480) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197744825) (lf 7527082324569524437036) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 1044949473161969744) (lf 1892581) (lf 1892581))) (node (node (lf 44531361882121) (lf 734172511369134104) (lf 1153049061109858372) (lf 44531361882121)) (node (lf 91277957880799342247591950) (lf 8264916047727113371672) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249731208) (lf 138550679928886) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 9002893888271801679880) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832446984211) (lf 112161125400616) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740197) (lf 7822284264148849655836) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 792718755695558664) (lf 123709085556881) (lf 123709085556881)) (node (lf 14020088513050675347516) (lf 8560027918612425900046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8117414155484147122316) (lf 684626310210977808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 963882476215304222) (lf 106115288719541) (lf 106115288719541)) (node (lf 794649) (lf 1062934734277804054) (lf 794649) (lf 794649)) (node (lf 3359007) (lf 1153011674626949142) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p36819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6421183daa527043c92a5291807e08040c251d1846a47421b1c74f06c61c6a942c23725094a3e2369156a51b205c945c8af0fc54a2611b827904b24a1e9138066a50b1b3c022825a8743229c3fa439d874210741ce52838c6e4a0632a8666a4ff059c32185baa4fb15ec3a9527b89e6067635b86ee833306740088198849708e41254757827205b23a9c6370ccd1c6e3ab86830ea51c6638d86810e3149e631c8550a4ef1ddc318809923961c2c15e92759182209e4568826a4e71cf439f8d20a4e320544348259018e48d2937c5ad0c3d49b604180b6a4d71cb43a852698e5a1b043a85267a4924982932c3c1077610ba92fd25f1632084c57052638c7a498632b8666a4bf08341128bf0a4bb11bc1e9525b8272065a8a8d151085d3c863ba8f20a14b1b3436790a4848f08d401582b5048d496609c8170a4af020c06c5255810602ea929d153085e1ccc1b451f9883247e445c416382c6491a928d1c71672493e10a8ae0a38f08341138c188433471c10c8ac9040e2b82926c7a90cd9492e06e829d01060b82924c49b0c6e18e425d51c5888e11b4247466fa38a4922336c66f0c1619b2428c41910b62142420c8b3108149269248ac7040e2b7a924c20d04322d2a923c6432255491624d86c5234a058c25d5243a4864914115821515a949169218adf04262c5a921c20d044e08945f741fd83c207f2920c083017148fe0f281e10171433604180daa17b42f48664a11847a0a7400f49fd93fe27f41058a10a47b1d9c742523ba42601a290bc03d242d0ea61d4825aa47311ac245523785ca1c9a91ac6db246148ce3728726a463126426150ef8ede1dd4877522f86be10ba916c23b0dca1a6a915c03b007a429a914c25b244f225c3e1520589ae4812912c4f70ddd488e094807ca4431b9402782649553012c0944a7b85da299a53acaa914f61cec53a4aa98e7a1cfc554521f80ca2036406921d916e1f12417c8af105d486e37682592423225c44d482d916a20b2902d2052422019290cd1f110f5485e24c84c3242b0194909c869242322d43e1520f942e082c515520d8022005c06d520b85360c7a904c557151d481e5458a2904122902902c499046e2054434825b0eb613128f4d1e9238d480e8fe9201a38a47fe514820b148147f65ce8aaf040e30628fdc6dd0de147e64638846a3ef117c23d51f59a0e47ce3758c4e8953125c25444bf893212fa8f8c8b510d147be308861d0a9147b66838bfb041e2c823dac85f0f6a21f42bc4b79846a091a55ecb79168a083c55e51eb913a1bb28f4c21f04322c623bfc7770efd479e0f48a169e8f03ec08481071e8d47961008a2aa3c70c7c39351e19bc606d40d18d89009a37f28efd1df1af2068c6bb51df836a06a46e951dd8eee10f43bf51db8dba1bba8ecc4970d46138425451d783d22b0a8eac1b90b462cc28e9c727053610ba397c72f0c3d47461b786a5005e09228e7c74b0f15473609c816e8e8f19643b1879e8e871d1c3a1869aa397110438587828c0b11b432b87a90f3e1b8c225863b0f1a1bf48e045318cae472a295c52b0c0a14c28e5c7a9239311b43d051c7959208345a651c5844e088410a8ab4a38719143c651c18f161e3439686bb0d35124e11c86c3071e0942248c493083612423d9c00d0f6a1eca380c7010a2146fe0438533017546f61a39158a19b42dc3b690cca17b1dd43b590bca37711cc3d151b98d721bca8dbc6a5048d46d611d83c304cd16be2d585af0c3d46ce11d86e104c946c6044831301b146be35a86f086cf0d9c21751ad86be0f528d5c5b502e146a600b8196a34f04e40cd51a58936468e11c801ea343163c30f519f8d7a150425d519d916e1fb2451c8b51145466e6e5861ea3331b1425b5197912621928cac8b71019204e39687648f7b1ef4409408f83ca023a184c309060a10ba443c8a7110d464e04580daa323005c0cf518f8dce099a134c23b04d1463609e8194a31704e40ca51898af6199a3fdc63d0ff5461e22981faa30b058c00f518382c2007a0fdc64303f5460631f85b8a2df07848b7517f8892123a8bec8610faf22bc3eb517b9a961ea4686517983c245b28bbcd4b0f4a353a8bac8a70fdd45ce396874ea2e322dc42f4823917a208a8b1c1e122c545be323916d889207f28b5c865112620428b4c447229d02d632380b48fef20dc45987f6a2c719248b1516790be22dc44e516583ca036a8b1c45703f9458639e843d0f01457e41b88b3117d457614d8320a2b71b7c37746f98d6a1d4434586ee8def1bdc33f86f8a2b3111c245514b8876452a8abc405225945562148328a2a708f411f842ea2a304f400f514f85360b7a388c4550e221e3a8a6c04b00f1452e3bb86350e7a1e028a4d13f08f5451e2fd8d3a992310dc21a8c90a28b215c41ac8bd106923ae24e849f0c3d23a647588e9003d450e1af829b089a10ba8a0c77707e61cf423d877f227f22ec42b513d889e0594895513b952a084c5fd513986ba0eca89bc16903b144d635a86eea2671b0425c4897916a205206fc0df001e038242cc57f0af61ea454a88590426341a42cc57b17f51f063e088588f631ec444b867c905722b44154829918e20a2898c139003d44be2c785ba917722f445d47ff918e1ffa896c445091502d60f080b50ff7114c0fe47bf8f7e1fea0fdc1e102ce07ea895c1e103f5) (ReplayFast.packedGroup 6 0x22d49388f7d25c2020c97543a9846e0ea2989cf7d01ce3cca02dc05b25d51ca61c8817487830eec1e092c880b71ca4958901b04ea40bc13c904100b6039402c8e1920ba03bc7be8083262641cc98b8ff320ea122497c835906ae1a34347915185a20b141879150a62f1b6c24c8237075a4a544388893103209741729256a6270164986c6df25f31bc437b86b709f94bae07d8f328e531ca482e52cf861646ca8d4c68d0d1e007a394c03d0e5241cc958901b25823fcc957872920e600f4958901b25823fcc11b86d701ca03bc07d8f7d1e66020c9708067034246a49678870a5c308dc3e592cf9126206412c80dd85ca03728d4c499098a170c8d480daa58312641d6929525ce4af695e8870a56319d48d9830b01de3df2394c6df26021ca2836c545096d1ca6394905c8ebb150c29b861e8e531d7480d803b20da1b7c39481c1261a019a394c7cb0e52224c1d192f891631b6c24c83a3078e4b9c7f9881b0b96214c43984c48ebb417411d906d0dbe126401e826504ce0e8c1e283d120823fcc0d7875d00ce00142e581870fea229c437872b098a40bc36980f120de0c747be475d85ca00f43e6885310e622ac395902f01e23df418e92e08e574b3c975906f0da648c233ac107205d130e83584c3262a41cc9589313203609d48178279208200ec34e867100b2417433a93010d1a4b0233ad073007619d4338906d0d4e41c496a85c910e221a444988b511621f0c3ae907300760e8c1d6872b1fe6018c0118fc30722072420553158d3a4bca989c69d25d14c4601e92d4879f0f2c1e7842ea5634ac4982c69d0de14ac636f92b0a477070403444c3a0d648ec26192df20e61acc02c905d007a1b5c980868d0dc2406c13c8275208240bc960c6f709fa4b544388869112622d440c87c3260a4b04203840d0342018c011929d1f8615140b484baa60b08dc1d1825d05ca4b041a882d3253a22a296fc6b325e5487611d8266915307040314899a43a018a33ec8710e42224c45444c3a0ba41b42619041260a406c96f868b0cfe1b7436f906f0df6070433e472b83424c2a33ed0730db608dc01e849925aa21ac43488b7116a22643e1867d00c61cac013802320e2413c7e1930f8b6a0e443aa52df838200f4988930520361b6c989803d261e12643e6885310e64c1c96f84c4a62707041d1803d26063fcc1e39311a0e64b5443488b50f864c3e031930d804e413c35b86f0a60700f424c85cb098a21a443788b5114e1f0c3fa9302a6174b0420653098106044406e53078d061bc2982c03d093208ec37091b504ce3fcc1d183c520e64a542e8886910de22d445387c30fea06c4981c063000a061a261d05d007a126413c828b203640bc11d86e104ca4b3c975830b05ca41bc7be86d3098621a443688b5115e1f0c3f180d1000606fc03153018d661bc21d4c6d907514bfe37e871680d711cc217406980d2000403552fd878a099a97dc6fd0e4d4be640c92e6a5ef170c2e58ff325eb07248d3523ba0d648ec35992b125e71b7c37852f18d664ba2954d2a90e254bbe39687870e9d487690e885ea5db009c2ee523ba47641aa975d2cf061641bc2b08f7ca5d31b8437852e7846e1b6c12d52e58dc246d2970d06f0df61b4c38f5229846e06bc1d3922900d148ee82e803d20da4b84820923b203608ec37091b504ce3fcc1e281b120e601a490992d4a477417401e84990db64ac4972923a8e531b7c39452e5a5c241041e386df007a07043948068a5c70bb412c52e1807a12640e2876d0ee601a483a907320e21f343e586df0e5a214c449887310324b8480d92e307a23fcc2e584c50da61e4483752e389321d943c885c320de1b4c26252e1893208dc36d825b098a0e8c96fc5c30ec948ee7f985cb036248ec26252dd85ca038a394c6db046e12643e287cd0f9622dc4298893113221cc40c84c504b2170c1728728a563417401e907325aa21a445a87c325614b6e43892bd04b11ca63b286910e521c9c33e86fb20dd4b66837879120e94b5624c86d70b921312967c30d2365429685284d920b9429601a92d51d960134027804b20ba3fcc80d90a51efa126410092cf04f6410495d81ad0b96131494d886f0262229c7e187f503120e8c94f840aa5ab039401a80ef1efa014c80d90a504fa4b5445a92d791361bb296ac237102a0964969c2e501bd4b461d1840ca4e308dc93852cf846e12642e584c510e2224c40c825905f241bc95c9074a59b1f3442992cb91421bb2964c2d1058a10ba963d17110d54b1617c906ea587214c43952c1891241d295fc7650dc614c295ec89310314aee0d081cd1f86172c098929aa5734a143c89072a56f003c34f906d0d460b4c827854501754ad68f8889a80131584837400780aa406c82e86db00a23df4000800700120bb412c881b10a621cc26285c30b920664959c3c720e54ac60e08068a55f03940118fc30272009c827849b253a386408380ef205e3df4041801f047e08f4957842f061e495a957c2d103e649b2956c2ef04b14aae38a92a98d221d3a2eec4970d5a168425545db8bb6184c2ee52a78b1e1762952c72d0d821a6a951c5a309554a8694a9299030d44ce24d9132a50b0eb4942529f8eea1dbc820839120e14a7601280211e654a6e24c84c5030a4a661d0886ea52f06c458fc5cb163d4a5636b85d109890f6e44987ca87b3)) (q (ReplayFast.packedGroup 6 0x429294bc6bb25dd1f2e76587cb0b864a5c82e52b3a34e001a94bc00709e21264366803d098a070495951a78ed641ca450c023037a019a3e5c0071d9613c414786e920ba140c366803d2616469c80d823718ae172c2e48ff320e60f1c94b8fc3004606f403387cd0f96214c44988a110320964177906f0dc64b8294bc007051e13c462b85c920e6172c7f983c7261a06628d3c03d000e1b34278828f234e3f0c01181bd00ce4acc3e692d510a641cc45092e2a34f001c278930d252e3fcc02a83c3234d4c3601e80070d9a126427881a103924acc9578ff2a617001c3ba9040a55b08dc95653078d9e4af2981c6a325fb1b2c37652f98e5a4bde360930ea5d71b9c97e52e38dce0f14970c81320e21a8437652b3800e13741478869116a1f0c95952c58262069c0c352c3839a01ea418c7cb0686224c418506b8c7e16ea003c00709921bdc83547df916a1f7a95dc4c90ded229645788a4902b20541a152a181c60b941a15287802e038a1a2c2370689060e32b866a8017002c0c148478dc21bba02dc8c7108e1062003c05b006a41ac82e849925d6001c026804f00963fcc80d8f7d0db63ccc94385cb098a21bc45387f5040206b40c483a326154a1e027901b00963df481782ed0db601347f980f5246f06b499141598262069c2d1803102b13cce10092ba800f41ac02d8ecb0382001a584c6890de1001e95080511efa2c2482e8f3320361b6c76592eb006a001c81780ef246e21a445a87c31d9641740318027209e1adc83a8489081a47ec96292c2a46f417496a9236800f01447be803504ea001c94392bca5b303bc03152bd846e09d497152a19d963fcc0d48f331fe6417480d86db046e4bac24c80350b9613144388869112622d440c87c325b240bc95080e525794a8682e86db25423b2a96ccecb04ea4ace08380689613068482e8ecb25d600d4959805103923df47e180ef0046018c3e6885310e64b5458452b3a0ba3ccc80d86db046e3b2c9758499006a3fcc2e584c510e2224c40c92b301ca041c81792bda61a41cc1d6825d20ea0b942448356a5673b2c82e86db03424a8698183ad246f4c3483948ab8dbe4c1a38fc81b10a622ac38f516d8ac24c6c42f45b38b9616ca799c6e125f12c2642f92d920e5221635992fe90cb0e8c0c1485f8da6158491845c18d221c9a2d9c49904f21b6c95e8293874e4b9a02dc5b301ca016c765807520d6016c76585b325d603940d081cb00f213dc149904e8b7b16f430685c08fdb012497045b3a0ba016c765906b25d616cc0d081ad1fe64b9480d86f709ee413c03a86db0092068424c8e1903723f0c09c87ed098a21ac45b885f10ca3ccc01685dd20e20e443ab840f02e2190c8b648658092046c087902f1efa0bb496181949073068c7e145b3a0d6016c76592eb0dee13dc82785b305261fbe0e580748fdb170c2e492b303350a4e02d8ecb20ba3fcc14986db00ea172c24c8047098a21a445a888510d622dc3f681cd25763f0c09880310b4605541058602852741747f985cb008e41ac02d8ecb0932406c149823b0dc2099c0e683a3078a3f0c8398131254116ce835805b1d96417497586f709ee413c03993211e6600b42d992e520361b6c3f7902f022a4c7c83786dd0de21a0435a90710bba48dc43247efa5ca406c36d80491e6600b424c883908160dac3f7839125ee41c426292c70bb91fbe36d80491e6600b424c8fc30b4607a40ad87ef114e21bc99284c4907301241e392c320e60bbc96a906f10d622dc42f85dd20e2207e35a91fa8b6741ac02d8ecb20ba4bac37b84f7209e4c84799802d00e6126470c8ff3008e172c14986db098a21ac43788b7114e217c3f687f50bba41c41bd8fc30722102c20783a3030e04bc0b8816d0b6645b21bdc02d0262168c0f48154852741747f985cb008e41ac02d83df0932406c11d86e104ce0e8c1e290730bb64a5457a886f05261da4453881f20e21fd44568187107204d4098837b1f860e445845321a0ba4bac37b807309ee413c08d810f205e3df4021932120361b6c17693231fe62194961840b06d64c9c8c58fc2a64f010c24c80310b4617748389327098a21ac434886d116e22d445787ed110a1f8c0ac815b0c06002c10580cca64f170c2e490730dbe204a961c6db046e0e8c1e3825d20e6206c96192d490cb1b6c11b8f7d00861264432885d112622d440c886904ba13141d193258b860662991c0430932172c10084c5253621b400588af0fc60332990cf7d20ba08ec37091b504ce3fcc1e285cb0402176c56e44b9893612e295ed2bd09894c7e024811b022a3ccc7be807f0ac20be498ed2312637034498cd28b10d94c5e32181f8a62b1a043935307a60e1d92975d0410eda1dcc8399071105b1b7c8d7434584b20d1440ac82d10294ac620f831ea55f172c262529d8dc2454627b819c8fe300c42d181310956061c42e84c3916a1fc202dd06b00b6130a836c3a704b519d624d906c80b7070482e803d00b6039470c8675020e40bc958901b04f2410407780fb1efa3ccc041931520e64c5c9828ff30d1a1a3c83a848906ae45441ac472b860e10ba33ad05d007a016c34e80e50cea1cac94e92e9203603bc9578f7d1fe64c5c9799072a4e30e241c0842e8e5700f402d867100ce49c43e6901b10a646cc439872aa5c34b5495e83a8a4e300f407280670f86) (q (ReplayFast.packedGroup 6 0x45d40064ac7962e2b7c1048ac6918f13ac269905e917b03dc0868f748fe3069c3f846d98db24812070c05101c122de023929a916b00ec94448b384f248a21c1c6cf070522be36992da86f706e41bd45b3809216ca456c44124ed002624d8008914f012c8174895806e4c1a449c03b2579224624d92a4911b0124960488b89324a52149c0490525222611a91b690ef1ddc8e546058c0a14c23c2c7770f09091611a8244849308d412441f183ba07c2252c4970949129e24b84a6895b125c256420383be080a12ec23704b9095e11b8256898b12642624259846e096242dc77722c11e063bb87808983126426044c78932131a3c1c7770f0520e627288388103216c04047fd90b61ff23dcc8950f71214e44a88768f77214c3dd47e990a61fa23eec8530fb91f3642987cc90e3224c43847e791261f9a3edc8930fb521d64568874906f22cc41b484b917a212a3e7c8bd0f9d2136463884c907b231c41e4809914e202243fc8af10fd201e45788068fab22dc3ea47af916a1eba304c8910c11213e4468608909b2224304484b9116182220cc84f0831212642584188fa3213420c47cf90921062040c7d101011ee63e78080801b1ee400647b78f6e00323d7c7af00191eee3dd800ca3cb1e1c35d92aaa3a31b6c02491bd8aae48c28dac1e1262d217e021885ea3630124973519f89b64c42123c6ab048d466602492348e031274380518d850e4742839c46b2379417624d919ea08301548da501b80a646c23fdc1e10ff5050e0f18142854b08f4152426584760992131c23b04c5144624e851083ef07840fb41f983c207e20ffc1e103fd094611c8250849b08e4126424f8472093a130c23b04c112d624d84b48977126c25d4369847e0da22cbc49f0b2d12de24d84b690d301544344f7d80aa4b9270cc053259d1d1e23887468e23126c8cc43198c8a1c42171c04300923dca004c53b096d001e839905d000e012480d823b00863df400482e3009a386495c90410786098418c8313231a10bc20584450819463e00f868d04c941d62c785d4a0e70b8c00481cb261541c608d8074a0db19cc3904ff3809e08ec185826485c73fcc98542dd85ba107c171504f828a074a7f9c0091fe64a6495947f58fea229c3f24ff39fe6406c0228006a05f045403a488f8c12106495b888e9f8713949514ecb81ea479241cc03125450e0e13b918e800f001c82e84d910720e0c0d0905d0012001c95c90410ed641cc83a9299078e4ad480d483987063fcc41c838303423b2c81780070eea4a7c8208fc320e93b2e82e800709b23fcc82e80071d96406c13b92c120e641b434e86a10d4641c482785b50e5a4a7c3aa506da0ba41b483a52b98eea001a33ac6bd0ce9450e2379142a56f225442752218402033a133c04f0476488437283150636099a8d3c2a7013922c61b581708707417400480070dd20e0c26c87750ed61dbc820907320e241d40e6929925f2406c27d92b511620f1c13b807d234e40ba94cc04f25d5469e7f98009022a3df4837c20115c141b600386cd04ee463c83792b9234e206e429881a9f8712242074f3384f641b2395c60d0ba9099e133871f877210ba1c1c00720ba1b340048e191f864c2c765901b09b21dac3b7907320e241d494c8791256a41bc0e5871f1fe640bc79984891efa101c08a838b07060d5c187872aa533001c26c86cd09320e8c1e38ff30b964b1494c84c4a56b001c3c8906f0e3e40bc90dc48908191c7e11b86cd04ee0bbc8c782590ce61c7a908c11501b5469e00386cd2595463e11b82ef2435429690886ec9d974c2c0038009009e469a434c23b07a2463a3f1d2b50dd91f2e3d9886a80133b2c004803d20b9002676581c125b23f0c003905d0d9a126476584dd256e170c262886d115e1f8c43488b50f864c8413e901b052241043e5902f2626015402990a50bb63df4031932900060b94186800901a14c4e00386e90a063b2c82e84dd264209f480d823b052241043e5902f25d6176c1e191b503920984372830b20de3df42b08b1ca14b001c765932104fa429480d52d99d96008c003932104fa406c11d829120821f2c81792d91fe60f0c02a826106163df40da905d000e1b3424c8ecb09ba4adc2e1932309894b667658023000e4174366849909ba4adc2e184c510d222d43e1932104fa406c09881a500c64b64852c053214a4c4a96cc00720ba1b3424c8ecb09ba4adc2e184c510de229c3fa818707464c8413e901b04761f2c817826106164a447be52b7800e3b2c82e84dd264209f480d823b052241043e5902f264e0f0c02a92f504c23f0c18592b700463df443488b50f864cac0d092d8a657001c765932104fa406c148904107860662993c0071d96417426e86cd09324c8413e901b1fe64c9c0298f7d0362172c2628869116a080407787c325360014031532984760f143738262a64f001c765932104fa406c1489041234f4bac8d353258476099c13283b906114c8e43488b50f864b62975c23b25d54c86765800709e24c7a441c8bd11054a8e24b86a325454c7e00386e90a06316a957c499255d4c3e37383c5102549be18592568b6316c4937530d8b4e12ae24b84aa84b708dc12d506d846e1b3c83652ef8d461bb296dc23710be0be496d52e38dc64bea970c0e700c94ade185830d1efa217c83750a581ca1f2c8178007256e) (ReplayFast.packedGroup 6 0xa40f4809d04660a9c23a83589e67011479952ab8cc215c2440c3910b6d1f762b8809f0fba22023f6c0070fda03e417692b7207e1db483190690f221e5499c832714cd1fb681690290fda4aac83152c18c6e16e295bc041256d4aae020902d207622bc951c7912069418e0209067256e40e20bec17d0f653ffe3ba90148fc71f8c9184c578f223e225d5c7911ffd2c7e833884720c52a3e37e88908d3f2a3c34f804f00f52c7601692ce908f1e4483447e98d5a12aa34fc6f70d3e211c7b887e9151e3dec0d68b1f1ee11a7e00388470fd2315c5d58a8f00fa04a434f85571639315e54787e9108e001c62b85571fe208040d68ad698af2a3c3f48c57163b06b458e4c57951e01f408d80e50fd2211c0038ff11fd23c9c02191d100fe21b4945887f019e2c84108857697ef15cc376851317ed2eae7f8855725452bb65768c5702f62eaa944c2ed04b1482620d83dca2c31adc25b48c785da49da3f4c007266a2a3c0038847118e458435b92088aeb034c2ba87e91101482600393330402231c8ed9339240b06b456c4ad384022b4a7fdc449225534d635b86b51fde3fec5a2c0310bb92a3e37b92890342211c0039205151e3dc47bf8f7b0d9a172c02384c510de221c3308b450c063de42d0876b0eea3e147c3930f1eed2fde34e84b6951f48149448a8f108e001c904811b25824a645fb85571a6a4aac965c5c91ff92fde7f885cd04022fda960c00725824aac99d52c19fe23fb47fa8feb0aae0a346295205a51206844238007240a07349608f711ede3dfc7b98f7b0d9e01242e58661098a21ac4379171110e20e45a28f78a5834a245478847000e482408d869f0aae4aac951d2a31fd11a7e98b869ea54701047f88ff51fd609dc9655209800e48241009340a40b48149518f76a40b4a245478847000e4b0408d92050d3e155c62952c1800e48249a0932726560e9c96052099fe203dc904534181ee28da960d327265a4cac13d86cf0082096c40c887123a208047f85205a58248149558fec994f32f40c08ca6a633013c03c52c795020604556527986ca050a69ed2052086405413b90289a63191c0fc4d2fa632033a680c67109512a3e5478847000e45846988f191ef23dc47bd80470b964b1c7bf800722c23de478c851f1a5e340433086b324f234f2963c02d0d9a4b3c96384c49a631bdc698533f8c2a199a952c04f239534c60038a8f22c2211c94a8d312556413482f8f310cc24a9401687b5259d4cf643f8578a557155c2e58d348b9b172c2e690669a633c9c7fa8ff11fde19842ab851f005a4b3c2b88b8590fe2182547c847151e4a240038b851efe1adc680c8471ee23dec2e5800723b63e0c69a4b859ee206847bd80470b961b34262886f110e19845a2c6030ede16649554a8f8dee4a244238007267a0734698866d25362a3c2ab8ff11a6e08045a24a8f800e4a545478b8517ea04a424482091a0134de79881e91f8134c600392891a62155c69b4d319e62198499f92a503f2191c698533f9e6219847e081e917114cf600392952512211c0e99337267a013c99f812923964ce45fa932704021dcc7fd533f800e2a3c2ab933aa67b211c00392892676155c69a8c530b963fd47f6827b1fd14cee82f8775207d4ce62ad855720c54cde2da913296af2d5c825876b20854cd62698f7aa5131bdc944533389a63fc2998c50d011d4cbe70b861ea65b08047fa532b84023fa2993c2011fd94c8e02185571e52405c989807f019e1f84945917110da12a43389230a643406481f827320594b06960903ea62f417c80c827720594c4e794851f202d459e8b392eea5cb40f428f8f2c908f1bdc0268847000e01e403d80e50396231c7bb9043207e1984021928d8d9a155c972469fa0be3dec80c902d0d9e4c2c44b889b0dda4bbc34f904d0cea41821a2d05f1ef6406481686cf00820bb4989928d042e0d12989d3131ef64c1c7b953138aee21ec44b91f12626417c8cc901ca6274c2c80c82e326231b34918530b80820bb43678258a60f4b6c8cc52e78d9a4b9691892dba43215da946c04105da096494680d2a5b31acc37752cf8a3e4762965c6db05da4ae69149198a54b144c28f8523209a418491ac6bd096d2d5e3b692a4908f013403d81c7108e2d5c37b8007257234d4629920510d24b0491a828d0b9241f2960d02d253f0a3482f4c598cc231625abc04d00f6071c423807902361bdc0038b5710d2472c94f8f831ef6156c831529f9a6a4a7c2e492a58eea41f25abc00725824a9433692cb0aae3dcc7bf8f191ede09ec0f48b56a597314c1fc87a91a014a9696092a51a6f198469b52c1a032417c7e08f3104f619840f48c5916af4a6c5ab484780f2039400388c722c21adc25b8513108e4a748b088c709a640b480c8f7b08f209cc1768041068a1b248a84847918e458435b80e50236476c42384d320323dec7e08f3120c6010403f81e900520be42ad80d1013e1f543f052bd814a007a95cd2a5253d4ade8e886db05da48a295ac7a909214ace31e844f03f94aae25c86c11f094a962ab92a38eea3dfa94fc77520bd4a6e31e81f8a52b03dc0818f189f07155c2aa8f82a513231c003527781a24a3412c52358b9240e2914c87310360962902d205206209cc80e520584f60a3480951cb861a46de3728264a2c3137c269904ca05f3ee40f48f28962f)))) (q (q (ReplayFast.packedGroup 6 0x9742bb905f0dc215e414a85cd207d0a567be9299052915e612e85770d3e417c37084f7099201cc2bc85cd8ee646bc8324579a07e3df40e687b48aef0974374933b0ed64a6483342959fe208040d685cd15b9034e01f80d284bb001c12e88bd05290a4e139829285c717fc2f58b36852b001c34f84c9052a3dcc7bd86db05c619849838f830aee3dfc27b8f790fba3e0428e86a90af221f443d917123e212942f284c48aef1dac40e4295852a010c00385570d3e132407b88471472407427b90170cc215dc43e887b22e247c4918885f098219c481085e50fba129428e901e9473010c2ab84c90d9a4d549184a0f8dba4bea423c69f09920a549ae800690271dbc81b4345970a2c7214ad019052a0d147f881ad20dd0d1634f8295068a001c27b80f7009a204c0dc88469027413400386610992204c99c87dd20c21474354857910fa45c425285a3108f496c7e04813a4b6413400386611f82168c5958b270fdb18dc28ac7530c2616e21a2c00704ba03dc34f84c920be4c5c1a2876b2672211c83142958d3e01cc00380f7052a1fb480c85570a291fb614a800701ee1a7c03984c9203a1fb42ab80430d9a48c4436887f26b11fb680c8295800e03dc34f807309921fb40e581cd102613dc3da800723a221ac8b8855705291ed600380f71fe219847e0904d0402168c0188a3926721f74830851d0f6a129a409c69f00e613249ad87ed039641a23f6c00704ba03dc34f807309921fb4990855723a221b443f86610aee001a3eec6b323f515c696f903281a70804069425d84ba3dcc34f80070cc23dec171851b1eee1f742b88f710b9606b459a866d09122b7458a840f042608245078ac502364aca2b8c661099201348388f19252a204c7bf84f71ef2147c2b88f8323f61ad47c28769103b315c7c348138a363ddc3b58f8724363e223eec6db099206840e581cd1ee23dbc2e584c510da21bc43f83a1110e4b1430183a3075a16642d185a51f0e3de47c286c1102612ec37185131f0615ba28dc7750ee61db47bf8f85105a3e1a12ec0070d3e3ffc12e90190aae13dc80b84c901ee198428d881d00de046c9898f2900fe00b43ee9323205e496c995481d8a36001c12e80f72032155c9a1934c8a37001c34f8fff04ba03dc80c855700e6145654e85cb0b923fa481281cb0dbe40543b991af20450a5654e85cb25963edc36f8d350de1097628a869f0992001c58f8fff09ee0a5408d866101ca4744439881b10da4a2c36d8557008215c4289851b103a147c28e8f370d6647ec3788f390d120be438b825d069a4b4240ec0411e5e01fc29180d120a60be435991fb20a9146e79e8ffc852b145434f84c9000e2c7c2ab8fff09ee4d0c28d80f726861a7c27b86e90992016414a93468a37001c8e8886d10fe155c53f8ffc8a2b1a7c03981a10992001c58f91d110de0e842ab8fff09ee1ba402c8a7d0396073479380f7052b0f7c1959357000e15c4527851b0a2a0a5440e8a9d0b96171c2e28deb1bde2132793cfef1f7e172c69bc131252129f634f80730992001c58f91d110da21fc2ab8fff09ee3ff453e8a7f9a6e03dc003855720ae29fc9a48fec94ff001c8e8887310361b6c2ab804126ae15c4527851d07da097417282f906a62eac1698a7f210e1e448404d37800e4a547934a7d8d3e1324003807309ee3ff40d081c71a6e001c07b800723a221ac8b8855720ae29f47de904b0b4600c436f9305095529f6003855720ae416452783ed14f941668e8887310361b6c2ab80410746097417282f906ae0d4c234844705a6123433085710a3a42043c89084a0af172454e4ffda07a1dcc3b69057105a416269bd1d110da201c43587d50aae4a5469b86610ae23cf628f851d25ca3cdc3b686b325e63cf269bcfbf1e5e19849674b1f80821a7c7ff84f70992001c82680f7163e3ff4037811b1e6201fc016851f1a6e496c7f8933304024ce436e91fb0d3a1a04254872710ba0b943ef80cc9ffb03dc9a09220963f1a7c7fe903f000e03dc03981cb1fe2080451c855b267247ec35a90650ed22c7a7fec7730eda4194416906697572eac7fe4fff9ffe48129afc0f714713ffe00385571ffe4d7c9b08fe90b964d8e0d68b28a6c31a7c264935b01ca4d3c003535f800e155c34f807326be3fa407b9348a6bf1a7c03984c926b54d7607b934f8cc24d3a9adc00723a221b443f855701ee4d66003857726af17ac54e4fff9ffe4d5c80e87750ed64054812921b204d4d5e003804d20e24a542ab869f099247449aac86d26a721fc9a8c6610aed3ffe003869f0992072c07b8661269e3ffc80e534f8aae4b6c8e85205a69e41a634f800720be3fc43b580f70402419c8348791267248140398a38a69f417c3ba876b207e419c83481cb24370f1c90d4571a33248642b8534da6923fa29a5c5a3094d3c9e79393498b962a72793cf270cc2147c2b85347a6863fbc9a2c1ad0b96283a9a1c04d00e94d069a09070a4433cc40768661244201d49a0c04d1fe206b410089fea4433cc4076807f0a3e34dc016804124424ce40e38ff104024d0442e88610fbe1f5c06680a105ca0a9c1a95341895245f634e91fa94ff0f642e68a7e9a6f3cc40168fc11a6e168c04f917d094d4886798807f01da1f742b88d3710f6071c3ef92211fe14cd6238842ea6673fc4100920497572eac7fc52cf80fe) (ReplayFast.packedGroup 6 0x48426480e11f66010411b87f11fc61adc5d5800923b61bcc0268f6d22421b24887900f00fe00a424c85610262172c3dd8873098d2076269910e8fe31fc4807804d038e01d40708fb3221e039409091170cc2134c2ab889b21624a9440e91209137155c26993068fe305dc0708fb304021fc488b8121221e176c2e5889b223213e498c807d2162073487683d9074e2f9244dd10f0b9605dc2ed80e11f6608040d68b2715b91fc60708fb30fe2097488747f181c23ecc07b820102363db403f910f007e134c2ab85cb1a5e130212ec0f702ee155c2e585db1539038602581150fe2440c5d58075223203845938fe281c3012c08a87f122062eac88c825d1eda01e488784f5222e038480785db0b960514081866103d22aac94d8a2481c3012c08a889b0fe2440c5d5911900ea072c876827b21620c2c07047f1822a012c62b84c917ee43b43f890b100ea072c8078b5710d6443c36d826696af2fdc876804b022a01d40e5900f039a3f8c62b84c922e246745ab837b1ed91fc65fb90ed18ae132408a804b1c320c2c88c82610d46443c1d183c3201e01d40238497039a3f8c2e587f097ef226c08a8c41210a2fdc88c827b21620c2c06f4bf78096045403a8c570992128427c86b9221e445c1278251059a0dac7b6854b0a3e2fdc7f181c7201e176c08185cb15312fde01681a10b4616545fb886298af04548a64c41850e09b488c8e1921612cae266910e913704540258b2b22322eac44d910297ef45d40f4815a9137045402580790992226a5d5c4f700f12cae08a804b04ba3db43ba90ed1656403c5d5910300f213d488b910f0bb6040c2e58a529757139444d4b2b822a012c3f74b1f8eea446244dc1150096229c44d91191c3242c403c84f9221e2cac041857710ba2d5c7f181c7201e176c2e58b1f07be0f641d38c4096af00c42d184a70956144c3589293059a4212595d11709423db42a5851f0206293244dd10f114e1b3459591f104ce403c0e58b1c8ee3012c03a453d8ee2449212ecb570106045402580790992097484286a5221e1b34376889b0aee42c4258c30b01b10976025811500f213245ab853d222e020c16680bb049e19fc2588ff3220609748584b57810604540258b5700ea4214166824b017602dc5c2c165089e191c895453d810604540258b8500ea2d5c84282cd049602ec05b8165089e14f48954b57809604541388b56970b045402580790106045402584f5221e440c595857716af49bc8584b2b822a012c42e88391fc601d4593c775163f0734876425d8d9e0974087807525de227444d9171112e20e47f181cd038e43b4799900e84bb09747b64b1d8eea43b2458c033095609242cc88b0950b09c413d8a7fa10a43b453ec49314731dbc8924847a5de440a3fac6cf04fa09623e7c7c50f86465444b824916f2096412d843906da0a6423187cf107e0eca3f2c03b04fa22822a8c7ad08fe1e8a2a5c54b0c1e154234fc6db00920bbc2aa92b88b2b00c49a545778db6012406ec89701ba096228dc6cd09aa48c443691f110fe226c5fb4269863a1b941344389863a46da12ed167163906262ca87330285061e0c48f7b030e062412e8007071215dc7c1869f1ee2172c45e8661180a355428d82130cda3ddc2448d128d3f072c28d8f768aef4a9445e4389830e039412e804f00e9099e02392ae830f062412e869f0992001c7bd85770fca3dc402385cb0fea4a647c3888b10de0e840c38f8326c5061e6dc804f0dca4a94133921d07464b147b7838900ea04a40d681f3030e04bc0b647f583123dec3f28f710b9615dc7bb81b3166d1f962bb81891ef6097434f800710d23e1c26487e51efe3df43b68f768fcb21a47c385c90cc21b5c02787e50dca4a9490e8f7507863ddc0e1828d15e91f967c192db097d15de0c485771ee21a7c0398f7b0b962ab237fc403091515de0c4825d039621a47bb876d1f0d0b2616486ff0aed1bee28987128cfb010c42f82f326350e2e1af8396852b1b9c132418984ba062494c82950086001c2ab869f09920e2c7be867d10da13042e592ca8cfb03dc9a9438b800e03dc12e818925320a5402185570d3e132433092e71c3641f442387690b92099c83d8a9d20fe0e2c2428073081d15d610085d118090626003829504ba013c34f84c90fca1b8427b8265243a0b941d1867d0eb221a437d871d0fba03dc02185570cc2062481e9045264e14742ba41898086070c5d582010b96034c3fa81888df71bec003467d8d3e132412e82950fca13dc370800701ee010c33e87dd0cc228e4825903d208a4b5428e933d10d928e63b9876d235e422a33ec69f0992097414a87e50cfa013c370921d04ca11bc00380f70086155c192841f091613243308a3920964b6c96a4a398eda070c81c8479150a01cc588467d809e001c8e5867d10d21bee07b85570cc24b6c021885f0982172c7fc467d8dc24c0402791cb04ca0b9402185571472412c823904525aa1b5c37d867c94731db43b9908b0d6a4ba23f2c29504ba013c34f800701ee155c2648a7d16ae1984373886904ca0b9451c9043206211e43f24a7da3962d5c373886904ca0b9451c90791fea1b4c91b4a398d9a1dd491b8fec8fcb3fd499681ab01a608c440487e4908f155c83c881da5b6217a3dac5b509751aa61798a668b9b1a2438945798e0615de04282a4852b)) (q (ReplayFast.packedGroup 6 0x4747b682dd055e06b4572413580ee403c88180330d62125c11a800d01ca03848698e951d3243b40d983fd222e045c08e8fb31eda00fc03f8201055e11e45bc880b101e1f7c3d787d7100e033c0668137026a027405082310a0e0bc417481ed03d6197444743fd80ee403c87681b3001a0e8403986f7163d0e8603b900f001a0384189810f1f66080456643138aca440c12090d31eda0b742a582af0a3e2bf203bd103001a039407090d3009a0a4c03b8f6d021e04747d9911709be19841d090ed08f2070c3f78805108a0c4c0f3889b1fc6071c1fe489b80661ac454c836f10ce1ef412443fd8eae462c1b583a307f91fbe07090d3052600cc3589171232a2a6425582491fc616641b5886524b10e860e59103222e137c02683a121623df427d807a8743038486992b7221d0c4e23c81c3046501de07090d3052600cc358800d01ca0abc5bc880f10221f5c8cb8b2b153212ac2548fe30b32147c0e391cd222e079c08b809d00fe3eca006c00d221e0e843f79119210a013407090d30626132426984cd00ee445c88181c70d6e12e47f180091eda0b748da82af020207a450c4313801a443c1d087ef2232421418986b114590c4e3f79119210a0c4c0268b1711362894881813900663f8c53f8a98962f1fbc88c908506260384869836b2686071c0e58fe3073a00bc35a82491016204444b91971532440c27b929d23b642c489080490db64ab254cc5a309552896189804d1136440c0198a2514ff219c3de824900ea21960e381cb10c928b644d9102944b00cc25585990b463f8c0e38170913701345d54865a1da0dbc7f143a1801a0e8488c87ef8eea1fbc87643a1801a0c4c887804d01c2434c74b88f30d7201e485884c909f2445c34f91fb22410c4e02680e121a63a5c14990850fde43b4146827310c90a4e141826b04fe44648588f7d21d90036006910e84bb0b54125400da01e0c4c7d9800d1eda0974149931921610a4e2e5803f01c2434c17686db11364464512886f10e60e8440d829321da01f40d081cd1a6e3f8a512c5cb098a055426688cfa22e440c35b800891371b6c26c82772452131212ed00f0b963ecc01f80e121a6132444d91190d9a1314439881b04ba42c413b928884bb132480785cb1f6600fc44d91190d9a13144359171009e097488b84f5220620e47f188cf00e90976807825d1f65226e8078fb309f2097488b4313801a3db480780e121a6012c03c807509920c4c8588045221e172c36d84c510d621cc8b8881b052643b40e68fe324ae0b9412c826b1136421488c849309ee44945a291028627443c0258389224200347b680790992020c80780e11d2e011c2e586d3098a176c4359171144a446427b88f30dc2440c84282650d6200cc25483130a2602ec920845305b5289644d8c7082ab172c26984c4801b00347d981552299234e3588b7922d612aa0aad10f201e05542e585db14a6234c44d911891a7024427b84f92206445c2a5851f1531226e07090d3051a0a0c53f415581c20404869400d82aa403c44d8071119e3f8c09880290019233e07090d31d2e07348768ecb04fe0a34139908510cb446447990b0801b01c40d080e121a603ac03f803f012221947f1820103d2233c4698a15001a4a6c8da83a1147e28ec2f0929091e71b8435c88dda43a09941289143049d21960d0803f01c2434c0e690ed04023b2c46788d3051a09cc3d9911921621fcc37088652439226e07090d301d6403c88785db26890676362825082ab01f407090d301d6024480781551fc607348768479040228d40ce87f1888e122c3dbc42505bd067607090d301d6403c1008479146a0674842846d22ae092a0cec0eb0122090415782dd145905560d080e121a603ac03f900f007e02440988029209e07a40aa908505ba08d415788dd013a1f5c3db4155a01e04c424991250b4a443c2ed81550932172c4798b1681c3226c858804f01c206740908deb1449067688b80e10992226c85884eb09be446488186e10339038644d90b1254a44840708fb3221e217c2b0886d10fe34bc44d90b1009e04846f591030fe23f8c6aa8f6d005203847d992a52242443c42f886b22e2168c7e184ab22321a7437084f90de537ae27a80789aab03847d9889b21624a94890910f10be21ac8b8804f0fe23f8c08d80791aaa13e427a91191072440a6aac89b216203847d992a52242443c42f886d10fe1584697ca7d222d3106362824e94fb03dc9a8489b8fe23f8c0708fb3113629f407281210236445c7b681b903d21984014910f00fe01048e8855710d621b43ea928b100e02740688233054e0b9423a835094fb226c3f88fe301c23ecc53e9119188201345d591030062168c69784f9222e443c8e8886b22e212ac253869d0d62147c8428f6d1a6b0b341274d2f9882315e02680789883403c88787f11fc6069c098889b01c23ecc36d8a858b96080445b4a7d950a29f23e5c13100fe00a43e547ef809a1fba3e5c4990f96099a53eca7d16392fde7b68fe303ee03a48f34a7d81c23ecc3f88fe317ee29f48424bf7808200bc5fb918d111243b41538be506b12fde367880b112e0964172877506ae43b45f2c48922512d5e1249084964f0a9c166908504e22222555d19523d5226e44d9119153b1364887489b91362896595910282b300c424b8131162e056244dc81d222e) (q (ReplayFast.packedGroup 6 0x3c54012824f21090d3e89086d500163c5401d805d108a3ecc088834f05ca096440c83db10cb04240324805a576002c78a86b9210a0094402910e908b1b5401d80f305f22026032922704b1201602e912100163c5401e86d30aaa485c91880e501e621cc1a78fb310360b9470c82592161200e1d184068fdf071487643a1a61a449202ed12100163c541d08f6d00ba1fb695d87dba232152e26e910e861f49ec881405d80163c54187805d22320efc842826f050a42c48768f7d0352403a1dfc00b1e2a3a5c35c8251049e11342a5900f0fb642c413c827521da434c16183be8fb7015447943bf8a96403c0d08e9706fe10bc23e83bf0819152e0058f15035e0694876838d1fc501760058f15061e01740d080211d2e09f4148828f051242c487690d3210a152c008805500a6443c8078fb3034a01fc42f8fe310d60e343ea824b02da0a9c0f3809c8a97152c992867f04a2093c1bf82c3061210bc1de8260861f0c3c887454b85960e1c125430f80163c5474b8293222e152c7d9830f223209f4148828f051242c487690d3210a014c185826104ca0ee41de867f0cef094412783870cbb0b0c217430f80163c5474b865d21a6046470c90b104de09e484290ed0d72094412782cb05860dfc217830f08fa0d5a32ec00b1e2a3a5c13a82812162421402988f28a97008407382f085271b4c01e80210aaa03fc1499230874344840058f1507424214144826f05020a1401291192162434c8768e191efa3ecc807910f098e06b407782f0898f002c78a84c909ae134446742f1806e0bc2261cf7d201e38647d986e12242002c78a910f0986098c0d680ef1f6615840058f15006e131c08f911709ae0bc2263c34f0806282a261d1211c323ecc88786d31efa403c37082e500163c5437984c901de48da1d0c00b1e2a131c87683a1216209f413a84c2898f002c78a828b0522130e869911907fb0b340f543a180163c5474b825d21a60a3c88c83138d724ba212ec25d059a093c125867f0d020dfc9928309001e098c15283bd085d0bc642f8293a426018a12ec38704b907b626a86ec826f132c95b413580560abc5bc403180620dbc1244045808a0e9c12d40e18d860942066c60b0bb100360c681428017033409b8135221e002c842800d01ca03848698e970d72094422681ed21621b6c0248293099a134c88191170e22045c08e857f1f663db48a786f305da01fc36e91210ac2034465f928b0bd221b426342939d2e002c84281ed216204dc35c8251089a04d400680e121a60a4c7d9804b021e01ec16f842522ae0bc4876847904e63112178cf6d026e113409a910f001642141c681cb1fc607dc80785db03d2172c5c34293a21e3a5c005908503da42c436d81370d7209442268135001a039407090d305da0a4c88b811d229e30c491b8273201e43b4174c04d039601ea149ce97001642140f690b1221e0034072934e83db013c47941eb8d72093a09bc00b210a093c35c86c31472446209ad10f0016421400684c900e604d40f59117022e047427c8fb31eda446403f8137049e1b0c51c41378d9a440c7b6802d0016421400680e5054e04dc12886c3224a177442e886123e21f5c133809d201e079c0f487571fc504de7b6910300164214070844d05be10940f68493071a44947f185bd03ee169c09b41eda1a643b4245828d038611e457541eba21e04d4881800d00e601bc264800b210a03848698e970aca13ec47986b921620944127844d03d643b413992b71f66043c7b6854b0386147c57741eb826a440c00680730992002c8428493071a44947f185bd0b4e1ab40188a9910ba47c48e88fb3021e07dc7b681378372475a09ac4f7019b446400590850ede44943ba849321d9002e00680e121a6002c0668117021e445c7b6802b055e443c269813509ee446414186a511121b345554135801a033408b9117021e038412082dd21a63db4157910f09a604d48078293184903368878fb3001a04dc88b811d1eda01fc07090d3055e00ac12082dd001613d4066900f0526013407281eb2232458428980a10fb62044122886500f507ae26c8c24826f038486980cd201e0a4c7d9800b0cc204dc021910e826f07ac00680e5026e443c2698c52819b3ecc005800d01ca00fc06691170cc204dc0f5881d04022fd20f5c557221d04de26484f7221e4a3488c413582ee443c2ed85cb09a63232066cfb30482003407280e121a604747b682dd055e06b410080771fc62b3c0e690ed04fe2e8203bc20100fe0abc015803f046a04c40f4809d0fa61f643ed87df0f5e202440880cd0cee08b41998b78801708d400680e121a6440c03b900f026a0a0c135827f223242c4876804f0dc2002c08b811d09f23ecc7b692c3226a00fc03f8fe3224a0dd40ac400b80ee403c88181ad026a0384869826b2162013c14191190dc248741d1826505ca09fc87680330d620904006911709be002c7d9810f1eda0b742a58313055e147c0398c8a8017198426f81ad001a0394100800b100621741178a99095617740f38fe30b3244940e68728801700fc3ef84c30016033209ad1031656440c09a8fe30b46003409b80730066038486988d3055e3db408e911703d6316209ac137039a04d20f5d1031fc6168c3f68c548367184c333413780ee403c09b9117035a0e8209bc077201e090400680e121a6) (ReplayFast.packedGroup 6 0xd0e41783428cef1b3426e802507731a943f1405d877201722afc70305490ee6022830d0dca4c54022830d0dca098c0058f151d2e152c88c8291051243b484283bd077219da2a5d1fb008905f691884c1019e19ec0be405d808a0c34372805d223247ec12ed315008901767d9800b1e2a01742a5800b1e2a00dc50c8f6d04ba4214012855e84bb011418686e500163c5474b82cd04ca093c12e80550d8a43b48079103035e0b2e013806680bb011418686e51d2e017484282630e4e11c43408703049e0944165922e80bb017458e434f8d221a043aa405d8f8a46540058f15004a22241538045061a1b9474b8263077a0ee439383510e06120c2174045a242017402291190fb61bb4842834f0d4a4bf21a7c7db069e3db402e800b1e2a227c1ed8afc95571a943658aab02692866010803725c11bb659583db113e1f6c890804522321b2c02e86ed0d3a1a843ba8a1896571f6c1a78f6d00ba002c78a8afd81f648ea53fc39501c128668769125109f0e3c128484780421b2c07f87e3a59a01923edc00b1e2a01143ed434f808a44640058f1509e20d3c88745778a2612a22afc0ef00c9157600581091e29146e0d48068869f448402291190d9601740058f15007a0d3c072855d242e009c88187e3222e140c28d455d8ac215547d98113222d0d3e0058f152242011488c86cb00ba0d3c7d985610aba03bc90b455da2423ecc2b0800b1e2a1f8c88b80f315410d3e890804522321b2c0058f1501060d3c88b884f0aba00940138023210a440c7f1853b248249140288267201d1576890800b1e2a00f402291190d96213c918855f0aba13141a791170122017474a8e990aee3f8c0da80670f8a45c48ca8847220614ec9209255054e114c444912b210a190c479c6c5097515de42780830aed211e35187d28aef002c78a803d2242011488c86cb00ba07041338067201e1f0c1ed80510272227c2bb90b10476007c24d8846909f0d3c88b800b1e2a00f402e88730f9a1f8c0e080668fc7011488c800b1e2a00940138023210a440c7f186c50a7612ec2da8a38869f002c78a803d2242011488c86cb00ba1554069834f021248c434e86a30d42008c4369103224a3f8c43f85b50ae6144c25d434f80163c5401e9121008a4464365805d0aaa034c90b869d0d4a042c8428d3521a5034e36585550fc501160058f15008a434c08380d286271adc279800881a7002c78a910f09b6448488786d300163c5401e804521a6017418991030d6e034c85882ef0d3e096488b881909e60f6c004806500423db2069c3132206448488786d300163c54069804500ba3a5c02988f3210a213c012834f222d213e35b84f300123db4869908505ba0abc6124313a242443c369800b1e2a00f402290d300ba3a5474c8027242e01942ae855f0aaa1f143e19171232a225c8f880dd098a42c418990850d6204d43e9c4ab095218ac2c6852d098f21d442740dd8daa4ab2069c04521a644840058f151f660bcc07884c721da037444b87df14fe42c47be900f1432034a06ec4c721da2bbc0058f15008a434c078803700ba1f0c3e9806500c203747b6807f15fa2c7e0dc8fe295fb03747b684c900163c5457e8b1789ce440a57ecaef0d6e2b9425b90850a260abc0504aef80163c540128023210a3f8c572c6b9144b0e3412844c780163c5402290d301e201748908a251eda2b940128027210a440c35c81c5098e1f0c03484c909da002488b4ae5944a3db40058f15008a434c0789121006e017451687c3098f47c488784c710bd29fe36a889290cb0dc44324a2580163c5402290d301e24484179803700ba008403f8a2d0f861f7c51280d0945b002c78a81c500c128968908a198ac2443a467c6b1095121963578248808b1bdc46784c900163c540228f6d00ba219489048cfa22e4aec0058f15008a3db488780fb22421b4c0058f15008a3db4010805d242e15847d9811914ad219688784c38da6130a422c4f30de5130e01080ff069f155490b42d186be0f5a022c00b1e2a011401283fd210901161a7886500ba002c78a84c3216201143e1806701bb131c8874045a2421b5442290ed01ba047c432805d112e011412c900f05ca0be41a98fb3059a0b44028924a89870d3c432805d2242002c78a8e191f664aec261806690cb002c78a803b006e42c470c8fb2908b0d3c02e8af9108a002c78a8fe3004603741a7811f00ba44840e886f71efa443c26490b1007a22bc0338fb30f86020c0288576908b2f9406e834f023e01741ac884514022bac1098acc908b002c78a82cd210a00940e4900f00163c5401c834f00ba448437b910f09921b4c0338805a426099a1a7c00b03823c5206ed11700ba44840058f15069e43b406e90b11c323ecc079881d038a01a4261c7c323e2217c88740dd80ba44840058f1500761b5406e8fb301e6156c17c8259102e4a2c068800309da211206ed1210daa017406e41bf85ca4ae206ec11121da002c78a8109037e037426b910e81bb020c0058f15007643b44598069201e1f0c02880dc869f2f9488b92bb2242002c78a834f059a421401284c3216238647be8fb3201e443c0798803835a0bc2261c00b1e2a445c95d834f059a421401282a700ba448401d86d510ca002c78a803b004a1f143e19195112e091412d836b10050d3e40288cf09860d3c85848cf8016))))) (q (q (q (ReplayFast.packedGroup 6 0x445c079881d038907be0058f151f6613c407781c5838a002c91d8f14838b07bc0e2911883df1f0c8f8809d1eda01748588fb30626445c40e82d4838b02747b68061008a3a5c3ba876f21da449429b9128813b018404e9119038a4cdc51c41c580ba42c40058f15013a44643678fb304fa132450c87c3112e00dc12c82e500c201143ba90ed0ede449497b81338d16170204ecfb300163c54073802100ba42c401b910f0db6136c04e84f3222e2bac2ab8873242e1f341378063077e421204ec6b723b60112030c05d21621f947d9800b1e2a00dc02e90b11fc6008c0e290ed04f206ec0f780e500c21f0c44b87c5233a45c4944825904b6434c17a82f7074a28b488c809d2206125c116911709c6226c54c90850d3a04cc127422d808a002c78a81bb0046047c7b681e90792169c1b9815a813b3f8c02e90b100163c540118fb3038a43b413c81ef006e06ec07280610f86225c94490d3145a446404e90850d6e011436e87c323e208b45a2409d8d6e011436e800b1e2a008c01b81bb01ca01843e191f1168a002c78a8023006e06ec07280610f8a1f5408f8f6d03d201fc04e82a7188107be0058f1503de445c276800b1e2a3f8c011805d2162071487682791f6600dc0dd81ef0a96445a0f7c00b1e2a3ecc0778fe303de002c78a81c521da06ec02e90b104f2008c7d9803700c21f148b8822d210a31048818045107209163f19118845b1f148ca800b1e2a008c022836f231a092488c86b10dba0c3a0f7ca031fc6002c78a81c521da06ec02e90b104f2008c7d98037054e111c45890d3045a01843e29195048a07bc842434185da0d020f7c2cd17ed04ce0058f151fc6008c02e90b1038a43b413c8fb3006e06ec07980610f92221c3e187df0f8a1f5411b8e951d320a9c1668f6d00fe028404e87b30a26147c28b852103de04cc0a4910310a21c4430484c90ab2033c328864d0c0509161b78244945b071458e4a039162434c7f1800b1e2a0714876805d216209e40118fb3145a1f0c44b835705ca280a516c00b1e2a00dc0778a2c94070174858800b1e2a09e47d980370fca0962458cfe300163c540e290ed03760174858827900463ecc01b80f100c21f0c44b92890fcb1b6c887454b81e601843e191f105ab474488741c580163c547f1805d21623ecc01b81c522320b5486984f10fca1f0c44b87f505ca44a424483571fc6071488c82d521a644a4244854b00ba42c40058f151f6600dc7f181c5223213c43f287c3112e1fd417287c5232a0b548698023024a2c9c1a8454b80163c547f18023038a446416a90d300ba42c427887e50f8a3ecc01b87c3112e1fd417283750faa152c1ab811f1eda01fc0f4809d054e0d422a5c1c522320b545f290d286eb08b47d942d580ba42c40058f1504fa008c7d9803701e24c2c40c83db037a01820e2c00b1e2a06f402e90b100163c5462c908504de008c7d98037038a4aec03341c5a5761f148b8800b1e2a008c2a5869d0d6e0712116c00b01de3c520e2ca99220501760058f151f6600dc022805d21a603c416a9119038a43b45778f7d103e403c892822d1fc6069454e82810d5e0dd4030880d049108b616a9119038a43b402e90d300163c54572908505020b5488c81c521da3df4807800b1e2a06a462a8af8838b315416a911900163c547d9805d21a603c402286e5006e0a2c6459085004a28b43e287c722e2201c0e2900f035e31c45c3910306d60dbc3588fe3184a08b40ba41c580163c540e2805505aa44640058f1500ba434c1458c8b210a00947d9803701e228b43e2919510ca449435a917118aa0114372823b170e0dac1b78fe302721bbc26488b11eda0b7409a82af14061ac409384f3220522c65fa91030d6222c2645c2d5223231663f1804498ab0b5488c8c5518b2440a638c00b1e2a0a2c35b80f1006e00945c3836f145a0dc47f187c3224a16d48f884b9099213cc88791170b96155c2604c598d6e152a62ac1a105aa44640058f151f66017486980f1006e01140138c55224a1f8c842828100c21f148b884e70bb9315616a8c55223108b60f3820108f208b262ac81f008930960058f15004e166427384aa97eb126c2da801f097602b40b94b8780163c54145802501e200dc03087c5232a219489286b50f8647c412482450ce21ac415791031eda0c4c5a2d1170dde2bae0058f15006e13248de910e953b42143f1c6b923f50f268fd86b522490b567d9805d21a60b5402286e504ca0b940058f1501e22a7402286e5221e1b343ba923721da410480742d5953a002c78a805d21a60a3c7d980f105aa068403487c323e20154887900f07431b34133431b8d3a1b1436183a122050b560058f1500ba434c14780450dca3a5c5a28fe3170e42143f180552082099490e90ed06360c541e481bb085e002c78a8fb321a603c4500812308f20b54575844504952e1e54e800b1e2a3ecc01b805d21a60a3c0788b451fc6008c03287c5232a0114372918d21da410480781a515f12d1654e800b1e2a0174869828f1f6603c402286e5006e3a5c3f180550272099490e831b062a0f0c1e4842f21da2cac84280250d4a01943e29171232a22c44328249220644941b591aa96570e4c12584530ead1f8e0058f1500ba434c807828f03522be229bc6c125ee16d425d85370a861e5c39747db8d4a04d2376c0870e01) (ReplayFast.packedGroup 6 0x15765da86eb17f5017e02f85810f5215722b1c8531185157e361824c8abb124420186570cd218dc1e445598e1621dc04d854b918221d4296453d815e07f229bc2d90a430a7c3894517a46a16da1e4c3c9164217e459943c98c02451a1dfc6bb0ea21a4438943a588d20ffc89643899786026c5a6405f8afe1604090834d023e0e245fd8bb50dee2f0c20c8b4d1806026c1d286eb18062f0c756805f15c20c6c2258719077e30721d2cc0317861eac38c8c1d0dd60efa1c4c7a9023e0d2c1a68121023215fc2c085090832145c1d283890791145e7d78ec11e4a145c5c586eb16c1145e1028521013630b428b8b008a43318459285178522100c7cd45098b021bda23bc6b90499106631e9178881332646a1809b17290f261e4831b06ea10240658b95040a2cb2204cb6b040a2c121e4c44908961c6420480cb197231f45b583c91991102638c8c991a862e546ad83c981360efe3858f64874b31940658c3887130e2406586eb1a710e263758cb4870f08145c543758c7a07f218dc46908061232187c03b09b61b6c0338301a426131209ac6b102690bde5058a05019627fa0fac17303c207d430f42f580a244c216ac6db04b1097609a80fd243d096e09d836884af157c217423180a609a2040c50901021ee443c86090832158c32f8477046109160289287033d018635280250f8a1f0c8ca8897111209243fa843905320182119c02501fa487c3ed412f863a038a04ec0fb00d10186367803b0fea096c1ae8463008b0c0441587d08017443c12b804500c2071485886db0466002c78a812f210a009401d809d1d2a3a6412280e500ca1f143e19195112e47c45bc824923620964133843906ba118c14c884910820f9c1d94245a21e011403081c52162002c78a812f210a00ec04e825d048a446433b8257008a01840e290b10db608cc04e82d525ad0916022806104ae0914119800b1e2a04bc8428025038a42c404e8e951d321b742799103058e0b5442e85dd235e449216ac04500c2071485886db0466002c78a803b013a225c8f8825904ce0b94807810701f6014486993091ed90b1e36d80250076485c03287c50f8645c48ca889723e212a42558b79049246c412c84c50a0e16342cf843906ba118c14c864f111d0976887804500c2071485886db0466002c78a812f210a009401d809d222e157403287c3112e4b4c12c4257825e4214352911922fa0112122c233013a316a119c00b0fda3c52097c04500163c5409784c9221e137488c86dd237104be097910e845f04b4526412f808a04bc12241538b4e1fa2097c12f1fc629fc51c412f845e095c0228061038a42c436d823300163c5401d809d1d2e008c03387c50f86467444b825905ca09741b5837f070e44a43cc842f0e0602241528727058e1a345088f6d025e07a40a9425d80163c54011917106360942117c257008a01840e290b10db608cc0058f1500760274876822f04ba3f8c0118067116a1f0c172889723e246c426283a30b864644071806084bb29fc29e425780163c543f7800b1e2a095c1c681bd1fc5095e0d081ad201e2c7c119823900c204e4595825104961a1400f8a1101060b7c5f2840e8467002c78a806100a2403c0d4800b1e2a01848878c592232137402281c521621b6c028900f013a08cc40280688467011403081c52162443c36d800b1e2a00ec04e8051201e316488c84dd0466206412c82e501ca037a119c87104cd08be0228061038a42c4807800b1e2a16cc876409d80c201140058f15038a42c4137809d210907160298388813b01140058f1504fa0912030c1c500163c5404e9103004e018402e90b11f6600dc0228e951d320b541ba80650f8a45c48ca823304ae06840e4900f0bba080489282f7095612a453f908516f208bc40f9118845f1f1c403822d0bea026c117425784660b540058f151f6600dc04e9103004e0dd403287c3112e017485882572512096c86983a304ba446435182f517ca102217ac23305aa002c78a8fb3006e0274881802706ea01943e2919500c20dac1c68b5684bb0174858800b1e2a3ecc01b82d5013a440c013837500ca1f0c44b825704b60e8c11987c5232a0184572908508161ac41b5824884af08cc16a800b1e2a3ecc01b809d2206009c1ba80650f8a4654030805d216219c4367911915ca4214124836b0816002c78a809d2206009c16a8fb3006e0dd4032805d21621b3c88c86c90f86225c1d1825705ca0974378423384660e8c1e44233877e0c3c1df90ed03420f241ba82d500163c547d98037013a440c01380650f8e201c3e291710bba449417b84ab00c204e461282f5074a17d41f5823287930b540058f151f6600dc04e9103004e0dd403287c3112e017485891b1221d0efe00581d721da0174858900f074e002c78a81af15a63eca1d2c06103ce05ca187c2d500163c547d98037013a440c013837500ca1f0c8f8805d216206642e1910f0db6131217ac2f705aa002c78a8fb3006e0274881802706ea01943e2919500c20dac17a42f7813a440c03086b114fe421217ac249072a421216ac00b1e2a2c5c04ec1c5013908b635280250d9e00dc3e287c3232a225c4448249112a1fd412d835d08720bd417b81ef80b6208415e41c580c20174858800b1e2a09bc13c827d210a43b45729118813b02747b68fb300163c540f791190626)) (q (ReplayFast.packedGroup 6 0x2164334500f82ce16e22cdc59b109940360c881d69fff11cc3d04ffd8412341a7fcc63d22793fd60b28d409fe302c48b14d4188ae44aa69dc45722c614fc8e14c8f9a8204ec6478bfb08c234ec23d833918b534ee66c885711760f2431e873d1a5e44ec69d8d3302ce07e605881f89d831cf43858d2f228222e445f805b106e0aa2412c46d0f523eca1c3c13b17f60e1c4128ec09fdf0d741d94825904a3f363d4889a9d833b045fd8fcd17153ce631d8f389d8304ec5fd83871f7e209265ac82905f520966478ec11fde34fc10a844903f60cac62d8a951a76350c1a58d33196a0a647f88d410c92458c8958091028a059466c843904861cfc7b88825056d3fc60fd8d3b08821c2c1e488c1104e0ae415e824301223db466c4ec19d8211247f7cd3f04162e2a760cfe91d82323a131c6e704c53fb6313885a9d831bfc236848b22ae34fc62d8cf31a820f7c66c84410c4e3b027f4c44b08da1e9c2474fe385320cc44564fcd840e2a527e1c74106f13f06225878c9f7f18f47dbc7a91f353ece222840509193eae80682011f553ebe0c983d69f37195c3344f879e9207a47e64f81906e0dda7bfc46d1ef71e9c2464f798f4e1e2a7bbc65923913dc621c824307ee0df27b7c46b0696122a7b6c16503ed3cf635f824e9a6f11ac69b465f887e197c3a087fd118a34ba79cc7ab0f193cce1c8875083df0a640f74f2f84be102a398c7310b2d3c5693a878296430f0c02a918a84b71ccc12d438797f63c541c38b209e2b2c845fd8f15041a2a54793c63d00be060e3d481829e2b34fc1088b20946f024415f484180aa0982415c6bf04991f4623281df10921f44420882b146d3b2e1b681f09d830d74121873d10b63a668af83769d2b18dc2ac4def8892491a6adc41706ed35561ae83e706ed354e3df81f09a9f1b0c35f878e9a8702c48b74d378696455a697c70b0c621e12664c4570f1921de31888769973115c0fd4825906e2092154c41705520dda646c47b08260de2645c87518e3141c2964c658caa19aa62cc6bb0eaa1a4438b4c5584be497237fc4690dfd309639e8a2c827704ec5fd4bf786ba0f9c4004bf588da122a5f4c453015e07dc0ae853d0c1e01b400f8a11144204540474be58afe18e43334b87814e007a5abc6bd09712d168a4878096570d74593c74110012c7e3e28062963b11ec89f8782962f18ec5874aef8c7a2bba587c6570f4a19a257cc17703a12bbe3fd912b0156057400f4a2d86ba200621e8a2c8767119432881810eb6080c1d9884110012bae36084b695af1b941314ad380a60c9209dc13b1a0e44ec09d8d0704122af45c582c588a60b1255ec2171a7d2a763d2866c950716440a14a7f84de424251cc25f01ae0c7a162c63d0a7904ee22382c502760d3423684090916123c8ab84030f4e33cc69f820b14722e2c510c0af144128e614b8cd908ca0d746a081df0eee189c21e805b1172216a51bc3af04020bea510c2df11630b6435f825082772884223840902762e2c10388b08277111c09d8408945b0de441b88bf0f01288669f82151529282e23684470f4e123c8b1864905a61e323dcc447068e1ee2504c58f0bad280e0579162916b09541d848b1869a2a5244dc05f0cd9225699f854c90f3014c00f43818b0a19b209dc1e1083218f4895844708da195c3d492c90f3e1234399813b07020f041b442c5858a2c82421c4470811207602580e2877720ac42142c58342083c1088879058a20741dd488f825204b4025807a90a718b442d481d903a34fa1ddc853111e18f468242c5834221e41088205041e08345108a931506078431e87fb0cae44ac44a82c508da1ea43cf842f091a0eec1c0840a912b08341088a93034221e410784091505223e43c88530a7a223c5878be9041a2a0a447c88f0426083c504488f95ae089451b4879888e114c429cabd10a6086c1048ad690a72c3c1028be890a349d415c483b88961f8a02fc05f1043111c40ec34d08111fe604687050a211fbe1cf842905b51fb62c785b68b83109416d440988da1ea4247405f8f52017a1e4c62d0e761e0202fc409088a017c3f183c90a6218dc2ac846d0cae1e7c95f86e30b8105ae0b5912a87930f2420447e98e162e7a1e4c4450b021f9420283c88fcb11b424644098afe102431d87ab08961e2c3c686bb0e2e1a4c34a86048fc70d2c3dcc46b091d16ce23583248b3f18f47fd45598caa19a2204c5b30afe16042b286570f521ee42ac8d391a862e542048cdd1ab61c2c2cf864d1aa5167e251865f0b3e14aa32fc4390c56026c319c15103e115663dc87a90cae16cc02f857f0ab233d45c88cdb1a9e0d740ee843f0c6a0f9c3bb873d0c6620ec41b87bf117e1e1432f81f1055a21242328c028cbf05443268d468c6710fc1bb824318c115663dc85b300be159428385590872197c67f8b770c621c2c39e809b0a5a158c3c245598a0e2dcc67486330ab1197e28387b90b6616042b2865f173e026c2c08d4108da195c3d4879f0b661bdc63b82430dd61f8c1258f348fc731dc08e8113023e092c7668f7f206209d460e901d10d24cb23dcc7a908da18f422481fd023e123a32fc70b0c6210e41ae86570f520f9c39e8785117e230441b887506f214b429381450122026c94d8b8b09462e5c326c6370cd116ce2c087a9191e195c33486370bf2326a2cfc8750ff1) (q (ReplayFast.packedGroup 6 0x24444828daf1cba38841198aab007600dc74d8e371b9a0f141344911851e36c47118233155600ec01b8e9d1c7204bc6e8490583ca078c8d2849b051e241494b8db31c4a08cc555803b122124160f281e3234a0a3c2da89051cbe36cc7128afd20ae1f6a482c78712092bf60f181a1036206f46e983c70329241635e849b03c6079438a87298d2a007a2eec6110c3639447358e6f0bba39b204ec02b0a4612843ba876f0ed61ca4147809c8e53184430d8d811b1e364c6c885dd8d764a5c39687871e6616e204ec52300561dd42ee809d22e2227439492ee907320e437286e31c7120e674e86e71c691ca601585230eea177404e9171113a4c0c3b586cd1cee39ec3c88e7c8bbb009c3b5876f0d461f148b884ab0bca177436680270d4612ac2cc89048bbb009c35187c522e212ac2cc87c323e224140bac03d0989027614780270d4620e425585dd0b32027457e8da0813b05d407e809d00ca0684590803b03c238dc3948dd696432c840bac1e11b2e36bc1c881750342072403380391b312c860f080fd013a01940d081b1007a377c59081750722380a89fc1e303c205ba896c39502e53a7e3c88d9292231aec39692971d3e38ec37e922c920b39ec73e92971cf100ae88b8e4500561dd471e430183c224044828209122100ae88b8e451b3e148c0f181e103ca44b489f91431c9a0c046f9914700564a640e68e271bb207a48b3801f1286172c720516783c208e4493915f84e2383a015c523222e391489f813b1b3e44b48a18e4d060237cc0f181e51afe00e48a7802b003d453e24d8500a28f367c88b8e45225a148c89f91431c9a0c0430b861b0bad00ae88b8e450476389c36782391c1e09c46cf802b1afe03ec404812311ad0c060d081e303960f1c6bf819f004203ec2e18e410d9a00f41808062a2871dac722512da22e39140f19143032a0f1c896514383c607946f989170936450c00f823b1c4d245e0f186110c36079471f88811bb216e42d181a7122e245400f488183c60784308861b02de22040b651439be6445c72281e303ca126c8d2801f1c1e09c43b58e4d120e069c6ec92f90ede392a89fc4c909ca13ac89dce3f1c8644c635e9118a25b1dac72651298d121c5a892c03d1c81448614882891c7a289470751198a7212da88bd0d3221f4c0429151038a921c5a876c96504122742869c1e303ca46a2858c2f91c4d422e216842703ca1b74370832101c501de08081a300ed421e03f80eb0141421601e81e501c60c746ce908184ea1b6c404507989de39ca82bc81107b602724cfc4db09da39c24cbc6dd24f504be0f2812e92a735ec833828f04ca1b8470d452581c6466a291c421085a0b7c82c8525084210b416f81e3084e07942919079135a254c190823b133d254e4d681e303ca265c4a98e9105de38cc11d918e92a7265c0f280e303c607944ce823b003e126c4a949ad935a415c6d550798a461494210842d05be18740f184270c2207942a7849b003e08ec1908845133a265c4d690791b5526b615782b31c3926764ce82f305da38d24cec61d0c2e184430d8dbb05de466a422c1e501c5148e2928421085a0b7c30e81e3084e18440f28e471b3e39247078523056a153c24d801f04760c84713899705f2038c6de4525884210b416f861d03c618440f289ad1c8e367c8408e0f056a148c2a6854f0936007c11d8e270d1e1a1c4b68271108a3912291ce0f056a078c0f2899d0a4614947218e3f0936007c11d86871c4e12dc27a8d7f04de25b2840c421085a0b7c82c50799b3a36546cd82ed0562265a82cc1e303ca41e24d6d059084210b416f81e303ca26b415882b320f2366a83ec42d084e478a404c1e501c6459417280e5101141e612782390d0a007a4d6c421085a0b7c0f181e51356267e4d6801e933b078c0f2899d133e007a4a9c9a3133e254c0658dc10a4a3652837c1e303ca25b44b7801ea0d3419427b9067a0ce09ac1408d7ca0cf382413a8d7aa0cb419414182771c11419670d826b1c61418e08b9164a0b3078c0f28dab20b2007c11c8e1d055e108421682df13554166210842d05be41647198dab03ca126c7338e75005a1b6c02490651c3a0abc358826b16f2418c40550658d0a093a831c8972512096496e8dc8a0b318740f1861103ca08ec00f849b0d0a153c82c8dab20c6093c70e50638936399c34286e5055e267c28f8e8120c63a2483282810de613e46c55065855e25ba831c28312dd416682c82b1135941663429059056626b282cc24f1b35265e0f181e5132e265400f50578562366a82ac64108a2473a697c22b1a5d413e1c7824ca09717d45535047847a08ec18f503d8b1e16e2817c3950abd409615083248e93126c24e85468e8b189463844118e8a1d2434d42c18d1619fc3aa42bb8582104415d50219a5e287e50f820b146934be11082151685240e481821712312af68a082af06f9152e22b878a870f18c42a58d2e82770e1c8f6838717f604ec55e4cc98c9233226a0c6491a812af655e8d069ffb05941ce4ff59d9e41dc13e901e9edb457c1be4cd98c923fd2193c6590f3d0c8e1938425064532460b391b4991f113c7b6413b870e2fec7fe813a8b3b077c3298507109a1674297413b870e341c5c590190f4a336409d8c911ff2323a66ccff919b13ebe3b18faea033195c80bc63d0cd133661f98cd890b3) (ReplayFast.packedGroup 6 0x46946c187dd1b0a132c016810503ca36342aa86d31222376c6ba887d10f6038c8b888a305ca41b425448618056024c6b98d85013a03f412e8523085a108430b861b04820abc16c886104fe419c6c08f7d25d635e42ef8d910ba21f7464b85551b192186210842d04820b640498d7300560abc291809d01fa09740f181e510c222148f7849b12da007a430cd8503c607946c685551342268c00f41479b261e1c6c7409381fa267c01580fd1642148c04e825d0d66024c6d2814704ea4ba46ce46798aaa36b20a3c03d0056078c0f281471b3646947998da300ca1f143e3917110fe12a46ed86711b5a485c117c557210a36520a3c03d004a01943e287c322e247c44678da30cf236748e886db10123652049c0930056051c1408421085a090416c906e828f024c01580fd013a0974291861d085a078c21086170c22186c0f2814705b24cbc11790671cbe08ec7be92eb1bda177c71185d1134e007a117c03d00422c8426180651c3e1f0c44291f123de19e41174147805603f4291809d04ba1acc30e81e30c2207948d28549028e07940f191a510c213f4628486184ea129e9748e2c828f187407e861103ca078c8d28549012600840158b21013a097401e814710d621cc8b887d50f9a421c051806500c609d414581a110c2155429284a70b32053489f89528a4b39a42928dc092a7278c6eb81c51b6921860f281e3234a13f469641478c3a03f430881e503c646942a4809300562c8404e825d0a46051c145861d01fa18442a485230056027412e86b3149a1f5e093908b0de114960e28e2a828f00f40f281e3234a00840a387d725e214948cc92311a0238aa292c5550aae1f7430e842d0c2e109c308861b03ca0c8429247d795ca00f443387cd00ca018c13a92f1037a375a0a3c03d03ca078c8d280211ca2051c13a8e2912a61f1443e8063130221843eb90871b7e071472d8ddb8aaa15ca4c0c1a103ca078c8d28e510952129c338859902ea44fc2e18ddb032e06946fa4953a2e21f5425490870ce236fc91881c50aaa396a0a3c1e503c608e44c0801e8127008401580fd013a097415382af028e1f0c8f8809320b2187430b86110c364cbc709803d045e3df49758ded1116388a117c03d20ce379a049c1470f8647c43e2802b055e0a9c01080fd0a46027412e828b045e254c26180931c3e22148f786791bcf38248e886db101236e233cc49b2319024e261849922e20a9c010861d03c6078430881e5234a15244428e69095219e43568e9b205e024c6f34953a2e20abc153861d03c6078430881e51c2e46942a48e61092e12a433c86ad1cf240bc6ef809396b2024c0a4422f80560a2c07e8b210c3a078c30881e5007a385c8d28549045d051e01582af054e051c01e90591c2d051e01582af004203f4590809d04ba019403182750516051c7168e171ca63df45728df9034a377a0a3c02b05160abc07e8b21013a097429181e303ca12644a9857310f647c491886d3028e46943ee8e1e92a71264015828b04ea0abc0f181e50aaa155c0a391a51c12387c4a9831d1b71051e01582af054e027407e825d0a4618743088549110a39a40a389e39c3e396c5728de6828f00840f08b91012605340a384a710ba278c3d7425d8c3a078c30881e51b52362473f8e731642135c8d4825d055e46aa0a4d1710f660524253425d9b52362473f8e73164246a426b861d03c618440f2825d2357386c11c91a50a9213fc4ec801e84bb46a401e84d70042079414084c300ca097474587c50ce21f548438dc71012038c18e8e30a35300f426b802103c6079428f8e65234a386c14082af00ca09743e38671105e485c2ab92a11b8d4676032922701b946360f181e522cf08ec00f40fd813a445c07e842d03c6109c0f28e7322ce0c8411d918d231f126c00f518d9ce6362473284d11d3d45f61458e56a2cf027488b8d8901fa3a2c0158da903ca136c48880e31b8d451e3599143a1a61bc282bcd9d1c6a38b44888dba908b0c844224f338042009c6d14e7d865e298a584c6b316121c5a737c6d3242d397e140828b1c251ca6349872881fb148c3ee80fc8bbb136c2738e608b2b00940108d9a825f1acc8ed40fd8a4639bc2ee809d005636a46c48e65004203f479985951c3604d4358881107b6397c12e8a190076371c0978e309cbf134473945959b123ccc35f8e5f0b2a1b24372922b1c6201943e1880920ad165637e86bf25fe39f42ca8037025e371a2cac6bf25fe144c79985dd1cca01943e2917109521ab4746902f0b2a378a73ece7d0275415e44b88931b8d3cce14090591c3539be291809d085a108416c8e6f0d7e397c0f281e3234a3a7e280813a9d3b00f490a919e9cdf1b742918421085a39bc16c4e7d885a109c0f2857d0e4e036c18f4e6f8d7e1bc2736ce9f1b21397e0f281e3234a132472e91db1b1139762648e5d09a2476c7394e5d8992476c7324e3789e2374204ec09d09e20274712c4d91b0937462728d828bbb1af42ee4dcd9cc219dc70a4b21821603f46d34677807a19da57ec12d22c92aae0248382922301fc07589058ac219f23edc043263909a614187da813b00ac291842d03c610840f2809d04d235cc6c186bd234a0b646bd82831556363437e876f1b1e364c3c387148bbb14e497f426980560a3c291842d03c610840f287750ede1dac2ee91a505b2)))) (q (q (ReplayFast.packedGroup 6 0x1dbc6f4492d9b4639440f4838d1bb90d1613b828d21a601ec09d892d04a224e42678e2b068a394249cce2d068a394a496c283142e24462678e169203434c210842722ae1bfc128921d20c90d16200921c81d71a4c342857d0e2d027604e822f01d5027688b8da9005610b4210823904760b6470d9065013903ae88b8da901fa024c0158523068a03ac476c1e303c207944a5801e81d7418c6e380eb03c607940f48de3003e1a1473988fb0dfa39940f181e10c22186c476807b02de05b42be85b70e961c4a476c0730cf3133409d4345a22e00ac29183450cf210b4213832509c119e607e9063012513868698264868b3a2c732842d03c6109c308861b03ca38c419082ef068a419413986bf04a2395c00f8493071a3a342df8de30b4e26da1a2c1e303ca25cc00f410589f21bda07ec523068a041407e87dd1cfd03f607e823b045e0414731802b03c6079437484e1003e39c42678679051a39549758493247a3a1a33cc4fb12f914962cc814d227e3782270c105005610b421082d913c6001c141906e820b03f411d822f1202041426a84e11cc1041648080fd068a1b9413282e5005619e4082871d047608bc12988ed1cc21494366804300fe155c98e48ed83ca078c07e823b003e00ac1a281c50cf2041430e8611045e152428f812911d9240629180fd0c3a184411d822f0a920d143ee81c50cf2399428f8dc703c60794739855710fb278400f4679805603f41a281c51b2a03e411d81e303ca007c6d28557025223c21a2c9a70cf239fc741809301fa08ec1178e631b4e00ac1a2842d03c610840f081e51ce2133c4888dc501b604ec03990d3003e4874342887d125224b44928901051a0b641078e5504a20ffc499487d83c6078430b81e91bc205bc0b68753074a0c06180887c8cf303f411d822f0a46078c0f081e512821afc12890d3003e48741d28939149a147c33c89c8949b07844c289c9927a256e4af8209139524e630e86110a92078449c895b041227224a0c0fd0c3a184411d822f0a92148c216842105b2250250bce65050638524c2ce610aaa39a24a0c1e303ca007c34286930e2d0d16153905913c608ec1178861068a13846d482af1c350d1611d8941045e21840f181e5068a366c6d486790506261400f4345820a0abc28f8e1b1c3e0d146ed49e39b4e0abc003486190c2368a4ecc6e125b126c603986f4934f03f4370910e8603086c180487d8fae256443dc20b13a51f5e0f08925128e085c49940fd81fa211401587d7084210b416c887b10fa41944a0906e9227078448949418c3a185c308861b1b4a0abc997487d90fa03f6210842d0fae0b640158523084e0c7c4a080fd133a283c832809d1329268e6e382ed1c61265670482ed1b7103f60158941084e10b418f887b08421f5c16c80fd132a0abc70b49819c1241949858e1a81fb03f4117c1e303ca463a07ec0fd10f618740f1861103ca1524117801e9283369443dc7d701fa00ac216842712820c7c43d8d9d1b2a366c135855705da30ca43dc42d128221ec21087d705b203f40158427085a0c7c0f181e521a6007c34a8727133a26544d982af1f05250643d87d701fa024c015884510fa25024a9ca17149a026c522494183c6079400f84d3027641948b281e100e6244e4838909924e228e102894e90fb148c210842d0fae0b6404986b32116221491291ee908b10b4213884490f7108421687d705b2148c30e861109361a14349910290c30abc70a47d781fa00ac291861d085a078c213861103ca08e48d2854921a6007c11787d7063e218443d92fb133921ee4d889b50a3e155c6e048619b3a3654418c55705da26d23ebc0fd03ca078c8d2861d0c22152411c8093003e08bc01585230fae368c2659165027601cc0f086170c22199c330891b128e08144b347d783ca078c11c801f234a1afc3eb8e2b03c2184430d8831092639ac128838d1bba16fc0f485a5128120c6210842709163944139847912f11f5e08281e10a3e132c476893912b627640398205122508be049842103c2109c6d28e610a3e24e44ad81e9040a08246ef89131392073424540fd9c5e369c01581e303c2184430d81e501fa09dc13582731cfe001c72a8239234a2b94249801f1cc6378474285bf0b4e07a44a040fd8a46078c0f0842703ca03f411c86bf003e09444948951040a0824484915712f103f66d3802b085a108416c8007013b0abc8374093805610b421381e501fa024c6c38e71164208bc741809d064238bc07182ef024e37142b08a6684bb0dc4610409d805603f404e825d0dc208bc216842704ca2bf4192422f8a4600ac04e80fd0fba0972049c86110f6024c015809d01fa097429187d70ace20c443e851f1b4a08bc33c487d9cc200f42aa85571cd2370437e86dd0e4e0c748408e2a9063024c430887b0fae159c01580fd1642144c04e825d0a4610b40f18421084e079424d91a505b2221433c88311cee156c6e180e322ce0c82418c61d0c2e184430d81e5007a15542ab8e1f23360a0415780e300ca0b9441846798cf2369243dc1e303ca16548d28f328faf00ac07e88611642148c015809d01fa097435987d71541218604985130056027407e825d0a4610b40f1842103ca35cc6c2851f1b06469416c8d7b110a0abc6c685551931024e291802b013a03f412e81e303ca024c6b988611af6) (q (ReplayFast.packedGroup 6 0x46942a380bd059a08e400f8e750d0a434c0e282511d2248742aa893d074a256a02ec09100ba372427180610fbe38ca030c0ed1b1600ec129806100ba372412282791842396435c8ae51bca03fc0288e751bfe06941498ad881ff01845728de50d7203b46c5802101fe078c0f291a51cce147c0f481b500c61f148b887d502a6028c74982a7209d01860768d8b004203fc02e8d6f03b638743568e8909de0a2435287e71c6600ec4238065046601823f3c05d1b9202443efc0530a461eee18589708d5b01746e480910d5a38cc70c805300551ab670e84e301da362c137824489c703b42768d8a848b03b46c5803b004203fc02e8dc902fb01940bcc7c3112e47c473a86db236205542628259074637fc2e182e5048903b602e8dc90122079402592110a45027e0f181e5234501765be805d1b1603b42b2861d0c2202442a686170c36027c0268e751bfe052473381790bae4d220bcce7500de04ec8b084d51d11052628f84cb152e01bc696409f8aca187430880910a9a078c0f2809f1cce147c4ef887c813f024421681e3084207840f2822f234a24ec4ef82e10136268202ec0ed0182159430e861101221534216842103c2016402e82df024e314473a405d8fce008401b80ed00fe159430e86110122153402e8e5902f23a442ad8a1922e21f540be87bb1cce125c28f84e313ba12a404f80a10d5a05241538e93205e37923ddc1e303ca1c448d284c900aa39d44018dfe82fb0244216842103c20b8470e828518ba2d6c04d8c2882f3017472c87e7004203b403f84ed019f00dc8e580551cea37fc24c8557035e018c3e287c323e21f7c0be405d8fce0084076807f147e01743dd84991ce901763f3802101da01fc7488e750932156c01b80c11cea135c178916d10be0b9443693292516017406781791bfe01541e1826082f3185c30d81770ba205e42ef89e70f651eee01b80c10c2e186c27686e5061a41049948dff0bbe39d402e8557111617444398c0513ce1f343dd817900c528fe01b80c110d6286474884ed0dca0c3482093291bfe39d4445805c943321ac73a84d710bd1f9e7198b1109da28643e3887f14fa1f9c0768059018202442b286170c22032c09286670cc228fa3f3c07f01da00dc3f380d116fb155c73a47e7806e1f9c40c82590db639d25a3c2f90daa156c93b4b119c66016407680c1012215942168427184209bc70e86b916222d1c8fd8329024a299a5a3c2f915b12c462ad8ad9a3f63a42560c1e115b22df45a3820f15812b6656c8beb040a2c4256cc21b04122b62628c55712fd3086719827d1d112c8626b907895fb26b415a8e0e92e3079402980e291db07844b881e111d92a867218e8301ba38ba544ce7714bf38041878e34949b18d42218782947b390c2aa8e40944f393c13a8e3a9447392413a8e34942f391426e8e4093c702741a249e19b8e13546e149b792fa243e2ad85571ced23fe0f181e5027601cc00f87d783c21f5c49888ff045225123ebc7d71207243c10289568faf086c481430186021f5a4d3d2eb0bb1264670f82891d1525fe5118a5f01362a5a3d0c4270c2e1e824bec61d0c2e184430d8dc5233615546e1497b9b8e09dc6dd497192e2285410b8a2692e3088c1048a3e927324e4713828f1c6124e613a827d1c8924061458e28918f38cc6ff8e751cb23a0436d84d711650eb60158d7f118e35d40298901084210b41d682df127200d46c58d73056636146be86db00a235e45d081eb1af6091c405889723e246c40c092bb098924e60f5906692231e448e043ad920200ac4638d7500a601443598d7d1afe10b421387dd1b1a0c8417792f307592056177881501b9240601588c71aea36140298d7d00a235e46bf8d8904ee24041778d8d1222361c26a888d1cd9244601588c71aea014c6be8d7f1ae624041778d8d05ca362413b80511af23614216842101be244416f8d8b056624e44a0c4d9027524e60f0858117862d941058ca09223361471286fd111a1c9c3718d90920335d40298d7d1afe362413b8d850db601446bc803504b220644388e2504cd0eb66bc8d7d1b0a185c213842b0c3636441ee85df0ba20eb465448c7918e3612473cdd11b11231e0608d731afe024c015842d03c2109c09188e700aa35f418f82ed118e286c833827704e607a46c48d8115ca35da473c6170c3635e42eb82010b9628f246ac5611979231e0158d7f0db635cc03f8093006a4a2446388190aae15844388d871b1a235496a8e6c91ab13642668d89132e360a187c1b10b960c3a049c02b0126367c07d80e91afe012c6de4093820e040407a8d7300963652015c523012603f404e802a919b078446688d50412239a476d0211511218609d834590c213941a248619cc213647324345899a39ca075c6850d0e007a04ec6bd09ea4462015c09d222e03f4049802b085a1084075823904760b64832896d10c20d1415790630476367421390471b2a0bb44b8434583c2249c11c8d9b013602544bf88d70afa24444bd40eba22e024c01581e303c2079400f8685132203ac03a8345067e2404499820712b10d1603a88d503c2233434282091202239a075c09d005607940f1801f13220a34342911701fa024c291842d0842109c1a280eb0b0201cc16c825111da24b449c848b060124e6308861b09260e342db893923aa168c10589609273) (ReplayFast.packedGroup 6 0x3fc05e80e50226047c6e48e4705b6070414791a500d21f0c44b91f12616099c71980551bfd05d602e8e81019239d427a8d8b007a13cc74486cd0992078c30b86110c3607940df8e1d234a1b142918de502ea3084148805300aa39646e48dff0bae213c2e587cb1d2616ec2d289ee82eb017474080c909ea362c2918de5037a06fc70e86c503ca078c8d280211cea00f42798e890d9a132403387c3112e47c40ba82670ede170c6ff8e9300aa38cc8d883a3109e07640cc4523837e387402e8e81019213cc74481e303c21dbc74985b5225906fe02e8e81019213d46c5802109e63a240df851b8ede3a4a0dfc1bf1bca017474080c909e63a240f181e10b6a05cc1c883a78eea39620dfc05d1d02032427a8d8b09e63a2414486a51cea00f436684c91ade076c45087c30ede1dd43b591f11d26396474b817504ce170c3e7930f1c650326064813b037e3724025851a837f04ec06481bf1bfe013428d41bf8182148c71981bf1cce0174740842d0842109c3568d8b0e920e9c08e81211c8e0c7c16f82ed188208044d68bb8874f05dc2918e33037e399c02e8e8103c2109c21580ff00fa36ac1008a1503d237940e68e5907a60e9c5194749837e399c02e8e8101ca03fc0748daa8d5b148c0bb80c90182016402b452382760324027851b9cea136c6c544ef912e09620dfc13b099a39d2064c0c91d1206fc73384c189ca04ea0dfc4c1037e36ac0648e89085a078c21081e103ca126c8d282e1003e39d426c88e9126a02544cd44e394b6026c53944c1837e148c0648e8900ba3a040908d8b052713c409d41bf81923a2402e8e81085a078c21081e103ca0a4c08e811f1b1604ec2748e67234a14ec0df42939cea0324744813b00ba3a042678e6701ff14ec91f40ed89a248c2064c05d1d0203246c58e75019f136c09d40c98c3a1844030852302422eac2a7858480c3047403c405d80ba36ac06480cf023603b403c80ed00ba36ac06480cf023603fc6e48e750aae0a4c2168427009e38cc0308e890d6e476c748832905f203dc53340618192013c71980ed01fe372473a855700c2387426a827118a503b607f8dc91cea155c30b80c90526018470e861b09ee3a24076822f009e01347198dff0bae09c4166c5cb18c503b626480ff1b9239d42ab804301920a4c27b8e890d9a48c4439881b00ba36ac067811b00c2387411d88ef12ba38cc061827104b1033e07f8dc91cea155c064805d1b560a4c24d80611c3a10b40f1842103ca0b6c723815301da04ec03784f7003e3a24141898281930b3407f8dc91b1600dc07980611c3a009473a855709ae032472c80cf242e48c4137828910e638cc74487cd0dc2410403181a91bfd033e36986db0dae3a447198e97061a4ca2064cd8b1cea135c07f8dc90aae0b3407980611c3a009414292170da61b6c7488e33061a2eb461980c9019d0b3607f806100ba36ac2b2842d08420b6c09581528527018402e8dab0aca1874216842103c218440f28547037e1594308861d0a8e01746d581e103ca0a4c08d80b88527399c73a84cb0aca091627e813a838b0a9c05e41bf85b602f20bcc6b10066487c5bc40ff80ba36ac07f8e470222018470e91650096362c0298e3304de03fc723805d1b5604440bc817d8622037a0bcce750db6012407f8e4700ba36ac08891650096362c26b8e910aaa06fc06f40ff80c201746d58565085a108419582db01fe078c0f28e7502f238cc11d887882f301746d5842d00c2108419582db02a6043c6c584d71c3a0094072826b009205f20a9c1e103ca02da07fc1e10c2207943a480bc80c301746d585650c3a078c0f0861103ca018471980ed01fe46947338547247e02f473a82cd00921b6c7238153021e362c01382751011054e02e8dab03ca07842b286110c3a078c07f91a50a8e02f41668e470472007c73a80611c6610b42138dc9063e20c207fc05d1b56054c36280ff1bfe071469a8e4681ff39d407680611c6601746d5842d084e05dc0bc8dc900ae155c1228e47063e03e407f8a7a848b07840f282cd023602da0bcc05d1b5607840f281791c8e044416680b682f3012c6c580611c6603b408582750a36018471980ed0096362c13a803502f1054e02e8dab0aca18740f0861103ca151c05e82cd1c8e07140a98dfe838b39d407680611c6601440268dc91b1609d495b415380ba36ac0f281e10aca184430e8547017a0b34723923f01ca399c73a803501da0184719817701fe37240878d8b118e04ec27f86b902a6094207fc42d084e03042ab82ed00ae0c7c0378cb281db134c73a406183c6079403080ed1b16013c8d28e67099639d2076c06109ae39d2030c05d1b561594030803500a6013c02a8dc91b1639d46ff855701e603fc1668e4701da1ae412881c5052639640d7828b048a2bc45278023016637940b488f2852737fc73a86170c22186c572838f1bca3a4c2dd85d70b9616946a84245835e018c3e191f10b9613020e2c05d1b56159407f82cd0c3a18442a3812b247d054e0138ae5071e379474981a51132054a076cd8b1d120a3c07640ff8c3a078430881e5017a31042a340ed9cea155c1008bac80c301840f281e3047201746d5801f0c3a159473a8dc90aae257c0f0893d0c2246942a380bd059a1a148698251243a08241d289ca80c301746d581e503c21594308861d03c6))) (q (ReplayFast.packedGroup 6 0x278c3688dfb09a637e2368c0fd00e2012c02785a700da0734308861b13c60d143628b57092616ea356ce31128238b22d3c6b30fba456c21386170f45068e17c8561194e2f1a0acc617085a109c194861b0bae36dc6f88df91c0238142e482f911a903f621684270c22186c07e81a302b2012c027804d063e37c46f98db71bf209dc13582ed1bfa37b43ee8ae5092638042778dd31c0616fc2b08df70b4e32ea0acc1a301fa078c015807b00ea434c08e86a50d5a13dc44086d1032e06541e381588da3186c30885b90c2e199c6fd8df71ba619848ea46ad834e41046f68df3050637f2352c2d720b1068e07e81e3037e1a946f6804d032a0f1c71181a30ed6386a352c6a501fa10b40f084270096013c0268db71be237e41388dfd0fba380419482f90ac22f1c581820516d11a9607e86170c36068c35286d10d5a0f1c2ea4301899216940758717069a0c0447f46ad8c2e186c35646d183c6185c30d81950d5b37f413889a71be11a9683881e3032e37f46cc82711be24a949758e011c0a1b4411d822f1bee4a947008df9099e434c7f982651b6e0b94337c07f01d215843ed41a383c6109c21586b325e605640cb86f103461b841ee41a3881a122470341598c2e186c2ea414983c219bc4fe40fd82b2068c07e88a7029241c403a90d30b4a1a940f281e30c221ca400f86170d591ca630b86110cce0c02075c1e303ca03aa356c6670fad1a960bb86170c360d2c1a6848904ca4c0435291ef045e175c0c392fb05ee1d24100890f12b91a9621086110e321c5c35d878a8b4b078c0f2872882931a9403e861701fa229c0ac804f034605dc21684270c22186c36287dd09ee0ca444085d70cce0d4c07f82d30292369c6e28e8301d216920a4c61d0c2215242168427009e0ca40f0866f0f961ab44be8dc1029236523e5cdc31cee169617c85a48d8b1b1417b87490d5a0e9c71647499b8e09c46dd46c58c2e1874308861b000e4cbc6dc86ad8aae08049af46a581fa229c0d1815900de1bdc02781770c2e184430d85d70cce061c17b813b13c208040d6866115bd0bde71782711cfd03f60d1815905ee03f4025804f034e1a940bb86170c36175c44080ff04d6061a352c7dd0d66013c02592f30ba103f617b81a302b205dc30b861b00ea03f408786a50bae220407f818704d6245a352d0d302ee10b430b84270c364bac13283250bbe061c35282830fba1ab2352c61702ee186c2ef8e431b7a39043528e4c8d5b185c0bb861b0bbe39fc7398dc71d1e1a962ab857485ef068c0ac86a500f608bc11d82f68d4b1af40bb842d0c2e109c30d804b009e0c7c17b81a70fba456c2ef81870ba209ac4ce8e2f1b7638b471c890f0a45174630b81770c36177c213842d063e390c6de8e411c4e3924726890f05f2148e2e88cbc834f41940d342f789ee41a40d3ce4522be389a0d1c159085a109c35f8251037e093c1c682d7012600ac025804f063e069c27785250d4a0bdc29181a31bb11a96554802a8b4b0bdc517817b14d514964bd8dbc8a371b8c39344ef89ee1bda0d3c2d70056012c213842d009e0c7c049838d09260784308861b0b7e13bc28d87dd034e26740378a1b14d2281453389b70a49146e277802b0096109c216804f063e024c4bd851b00de0bdc291d1e1034609dc6eb451b8056012c91144ef8c3a18442a4802b0096024c7218dbd1b3e38fc72085570291069e447807c82b30274277811d024200ac037804f034e1afc128838d02b1069e37b90650276391471382cf099e0e9a0acc4ef023a0484015804f00de045c04e83df0c22186c35f849304a216fc015803502ee185c30d85d701fe08dc1b581a71b8639846ef8da500fe05620d3c0c90cf23772064c5cb03c2069c064892d158913be04e81770c2e184430d807d00ea132427c80350096013c2eb88810b7203fc27786bf037e093c16b851b1cca378c0648e728a3708dc36782771b7a367c72087cb1bb113be30d86110b72185c0bb85d7058e0b3c06483a79ce609c470b42cf9c2a09c473242c79bc609c46ea41bf859e3cf207fc61b0c2216e430b81770bae38b47158dd70193172c2d181a7165d0176064805d1d020b1c6c58e7509f23a2436684c903c603fc42e91f104ce1dac6ff8e970eea013472c83c70396065207fc0c900ba3a041638d8b09f23a2407f8e67037e387435880330992078c0f084ab153216646f2816f039a0e9a163c0ff1cce032426482c70f8a45c43e191f11cea016428092ed233e3a4c4168e96858f0b1c0728e75007a03fc73381bf1c3a00cc06484c911510b1e73a803d00b203fc73381bf1c3a00cc06484c90a020b1c6ff81b109de019c031826f050238cc7238e1901de3722277c0c900b203fc2808e751cce06fc70e86b10066132421086110f8a1f0c8b891f125da12ac8cf82671d26166474b86d30d6a1cb4748874f0f221e32163c0c900b203fc2808e751cce06fc70e86b1006613246b781db09de146c1638e9d1c6621a474b451b81de3724028916489df06fc70e826f050a38cc7be8e58837f06fc744851b0d7209441c78e590eda13ba28dc05d1d0203240df8e8909f2362c73a80ff1cce1ae42648e9325da21748f8919f09df4bcc74b41bf8a36124c1d3417585ca13ba07fc0c909920174740842d03c610840f081e509e613d47448e751b161b340ba8dab0a76) (q (ReplayFast.packedGroup 6 0xc0697987a2845f0c041178d888cdf371c1448db88b4f1b9418692fa8b4b37f41448dec8aeb01f46bc8d850c2e186c9948d910bbe15d42b08d8d09c31b9497d42c78dd604ea0cbc197058d12c6258828504f23822258ce2904de384a1d3ce570512384a075c29101d50c061808e3104de386a180c27d05123822163ce5704fa38a2117cd7d04e235ea0d5ce7309a239920cbc29104f238c20a4c287052235ea075cd89050a386a03ec0eb027601f44ec823b009e08bc1a240fd8326074a03ec0eb032e01f40df80fd0b4e1bdc3a440eb832e01f40df80fd03c6185c30881e501d6169c3a484f909ee199c18082c704da001c33081c3074e05240389165003e06ac6dc42c78c22185c3338e2f0cc2070c16343018c3a184408d807300de152418042c79c5e078c0f283a7029201c48b2801f1b7606ae07b88f681d701f4952804f047613240cb81bf01d606ac25883e9058d12c630b861102421b12163c6170c2223b416384f90ccd0fa60f284b0858f078c0f283e9050e371c73982c71d150fa630e861703c6184430d81e5265e36e470f82c78ac223c400f40eb884203f402780eb21a6169413290731efe1c520d5c04f0476078c0f28729003d065e03e80fd032e08ec027822f058e06ac09d84fb058e06ac09d83e91ca64a9472d8e570d9604841ab835905ca0c2c1698dbf0cde36820d5ce57009e08ec11781aa87d30fa426481bf1c26013c11d822f1ca200cc9528e5b03c2394c270830b20e636fc2b0885f10d645c44678513017e3684074897e89c3013c27043e9809e10847b784e0858f4a9402784210c2e184435986e1236638643798dbf099213e472a890f0cce03dc33089eb153e3dbc47f419781fa07940cb8dbf00960b3c06d41a3838e01d20cbc0fd00fa06fc2d38e571c5210b40f1842703ca03040d1804d058e065c1698da101d20fa41948e5b05f2133e47088df003d0fa635986170c22476c27c8a0f0cce41cc4764197885a109c0cb8352858f0304714861d085a078421386110242046c72a8da107d20b1c1948e5b05f2156c4d98c7b16d208bc04d8549196d0fa60908e5503c607941a48a0f1cb60be42ad89b51366007a0d1c0fd00fa06fc2d38e570d66185c3088df50402068c09083e923b60b1c264806f069a1b121f4ce55018238a421684270652396c17c855b178d0b1e08d81210d66476c44284f723dd068e07e8df5040210ac21383d3018201f40f081e5034603a46d081a785a602da0d1c07d01fa06fc2d38e571c5210b42138a3304aa28bc0cbc7dd065101f607e842d084e065c352804b009e0c7c03e806d034637d471e8dbf1c5203d410082ed145d068e352807d00da03f42158427032e013c1e9804b0842122c3e787d70402068c04980f701ea1ab472141a3946a0fa4519407d8d4a013c025842701fa108424584cf158201f429281a30f96158471a827b1d15068e72b82c71c7901f635286170096133c03e8427085a013c18f80fd0856065c1e9861b09f24b6436f85df034e37d46df8e291ca6068c72d41a78c2e065c352861b00fa13e496c86df0bbe04ec21380fd0842122c0258ac1009e069c3ebcdbb04e636f2267c42701fa10842458ac10dfa01f421380fd0842122c0f091e90d4a012c216804f063e065c30b86110c361c9c28d867f0dba177c267813b00de23b42bd8b0f0e25133e352804f0096149403e809d01fa069c72b81ab9ca6133c72841a78d4a013c0cb87cb0f9e12f410081ab15b901f621386a5009610b4027831f01fa10842458ac10fae01f409487db034e1f7c50789b68fbf38bc72a82731c851f6e35f82d7049d1f5e21380fd0842122c30b86a503c247a4308806f0cce23b2352c42701fa108424586170c2200ac352807b00ea132408e86c58cce078447f88030fb51a9601580eb21a61a9421380fd0842122c0f181e50fae007c11d81a70d8a1bca3ebc02b084e03f4210848b03c21ca4466811d00e604ec3eb87df097a27223efc1e10c221f7c3f392811007200c1048217128d200e43d89328fcf250c10489ce8fbf18443ed928112c51f5e07e87d71ca51ca60f08728832f013401586a50fbe069c11d8869045e065c3f380790d5a13ea0cbc04d03c6185c30d85d5032d1f9e03988608fbf013407591428fb70784368c959124a088c4b346c583c6078430b861103ca13e4039866711da1b141d3801f0da2259a3ebc61d0c2e184430d8e41005609fc352932e8f9f37c4139826d1be606fc6f647cb9c5a09cc72047499c3609b471845a78b4e0a1c13d8e088b4f384c1388e28858f0a3413b8e2881fb03f42d382c7047608bc97888610476078c0f081e500e6434c00f921d08062334394c6d112b2087c49246d1840e084c49946c583c234bc47646ad8a7e48fa1d3c1e111ea25141038964858f169c16382f7a2ca0b3e087811500550b1e2d391470b4e03f40e581cd03420bdc26480730d5a027416381bf0d4a00aa163c61d0c2e184430d82c71bda36e470d932f1baa382409882010b961b3c45b42c78c3618442dc86170bae1d241638e311be238b46eb86cd02622a12163c3a7058e09c41678dfd0b4608042e58c0c8d5b185c30d85d703c6079427d91a5030e1b146f882711bf90bde07e81cb0c2e186c2eb85a703c60794356813b068a02748d28187074e134c17b45a781fa072c03885a70276) (ReplayFast.packedGroup 6 0x8c1168267120a0694029801f093637346ee82d7205e02f4735853f0d42034c73142678c3a078430b86110c36079499782671cc108b60f081e51cd2099c70f41a583c207946e082671b7103b60ba80eb00fa01740f081e51c82392436681a505a603b20d2ce410476014c0d29217147a044c8b241a583c60794013801f093638fa0bac0eb00fa017421681e1084e0794190817500761b3c0d28e411c9222bc6de822d242e0b4e01380251c7e383c133c54504670b5c05e422d947a044c06f41a582ea03ac0d28d710076024403e805d03b607840f282330a7e1ab405e811305ae372c70f8025045a0192119c1a51cee016403e805d03c2079433b8e1f05ae02f40dfc13b0a8a13fa0d2c6cf007601f402e81e103ca0bbc06e8383102a205c33986a3054e229439080bd0a7e15144c28e6282eb03ac03e805d1c5a19dc3ed8e0881d701f40158093006a03ac029805102ea069411981bf1b3a38b46f880210d9a201403241bf80fa00ac075805302ea06941198051006a024c36782671e6600840118d9f1b4a36640df8dad1b2e2aac45986a11b424be46d742678056014401a809300fa01943e188970fea099c1778e41061e37ca133c02b00fa014c0288a88846700ac01a80931c8a36a47188e8b004246720bac1a501d6017437e802b00a2014c01a809300fa05d41198da51c5a37e401080650f86225c3fa928505ca146c73d423380fa024c015803501d6014c028805d0dfa099c0ba8233037e1e446d9423380ba1bf403e8617084e008403287c3112e47c41d08df31be208cc3fa8ded05ca037c28d8e050f3e1d9c1d4813b1c0637d42be8787071e0efa0bace731b5238c46fe80210db622340328e8f0f8605d428d426780ba1bf401580eb00a2014c03e82d305e2099c7398e311bfa223428d8e8e84cf03ac169802b00a200d4049807d04ce20641ed887100ca00846d283a11b31099e03e80eb05a60bc402e86fd0056014402992fb0a36099c7168df9250a39ea133c02b01d6014402980350126099a178c02b01ae024c02c850315290b4e5908e7f09ba39c2133c07d037e008413384db1c6237f44468e8e84cf137403287c323e2099c6f88dfb0db23812133c6c904cd06fe6d48d991b3a36c426e888c837b244430b84270856186c39b87870f3d06c635184a8834f2a3c74641a589b613c473941499b72217c70f40ed942e39046de8e451c921b2c2b0921681d701f404980590246295a068c6d501ba096417c8dbc819339343c88e4e814338bc1768dc480fb017407580c900fa03b435f87db0056093c15381a704a20e3c1c6893900a6015401a8015012610b430b84270c3606c41478e731bc636a46fe8dc70046069405080d102920c9474585df1d1e0bcc29140a180fe39cc35f84210c2210ac30d85610aae3a2c73f86fd245a1cdc3c8878b0e26144c29c80a11cba1f5458f41b1819201f449c80ed0fb600ac02986bf049e0a9c0d38251071e0e3402a8035002a024c21086110856186c50b8e411b7a06c46ec8d9f1be601fc2b08023034a392403186fd245a1f1439b87910faa1e2c37d80a081db03b472282891c1d03b614782811c3501f6064807d075a35fc6c487db050635ea068c6fd019210ac30d89390dca069c82081b1051e0a047398dc71bfa386c24c803d01e21afc3ed802b1b520054010807f245a0944127838d071e0a9c6f18737034a04c499482e501a21f8494587d50f6621b43e390870cf603b403185131cca132438841b18192285c6f98e411c8a449414486cd1c1e48c435f87db10e6024c6cf87cd0042018c89081a51bb1069e0d38291051e38f20d3d17d1c89032696f80c900fa069c3ed83ad0056015402887dd144606f40d88e4104ea38b20decdbd04ea36ea0d8c02b00a2109c02a842d063e024c2b081b1133a42c20d8c12314cd03fe82b8e26819301f40d387db075a03246f9827525e237c2064d3010856109c37083dd0c2e1b740d386b30fb6094403e83ad03620e3c57283df0c36177c34481eb0c2216ec0de86f705a610140df831911e603fc13a8e4101923762169c1d1081906fe30b86110aa2462438941bd834e01f43ed83ad26021b8451341b18362240471341b184ea09e471e41a780fa4bc40794149885a109c9948ad325d503ce8338e271c1e09bc6bf40eb80ba03ac35992f30c2e109c35240eb80ba06fc075807d045e03cc6c481490f7635d40de8d791b0a3894366923705ca15d20a4c07d01ca05246ba805307d1052603e80e5034e03a46b940f381d601f411781bd0b4a052407980530cde06c407280e7034e36a20d8c0eb00fa08bc0de85a5029203cc73984db00a619bc70d802503620bc42d3899081e703ac03e822f037a16940a48e1b004a06c401c92eb1d1e03cc16987c300c6136c73942d3a3e2467c73940f381d601f411781bd0b4a05240f080e507d219bc07380f31b5239fc169853f017d06f60f186170c36015443483c30baa067a0a4c039051201f411781490d8a37540de8023093613c411d861d03c6185c308861b03ca007c99780530d9a19bc13388730f9a018c07280e7034e366a362c6bd074e2d5c25d85390a050e9e2da876f1c4105262788e9e81d701f40df814901d60e9a0a4cd81029236220cbc1971b1235f413d8d80896312c46bd8d7d04da3602352c7dd0f45069e0f081e5034d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394c23c89d6829308ec03e805d03c607840f2849b0a8a007c05e803500a60a9c0328dc30f8e0bcc1a140f180060174000808101d61b8411d86b30dfa0524730849b0a8a1a6c078871282930164093c4a1048903ae040805d0fb6000c716803b019239c4085808100ba0004359807d1c2e009403287c3112e037473b86fd0dba03fc73085450e26126c07880eb0d3503fe01280650f8a45c40f081e502f206fc46740eb9ce2017400086b300fa185c2a284bb0ea619844c5408180fa0324001802b012639c404080350026005402e80010d6601646d2802100ca1f0c44b80eb00a638b406e8e770dfa1b740a440eb812610b42138dc3024e1f7473b89b7064a1aa2040c513005600d404980030192000403e805d1b4a008403287c30f8e225c43f87dd006a39dc06e85731c5a014c4db40038002078c0f080810042008c00185951b2e2b946d080ff02e60e5407540ff8002000c04080210046365c799859515ca36842da80eb8ee636ba001c05d000202040698023004a009c00180c90d6601f407580071c2a3754085849b0a8a12ec2cc85b51c4203fc0d292b70aae19f47048e1f04761b8437e81498e2608d434d40ff807a078c0e0866100d21f0c3e491f1110e4b543018e230ee6170c2e58e131bda01441e3819e81d70174000808101a601640f081e505ae02f42a2824481a7009401381e103ca07b47998e150a7e08ca040c03d000201f402e81e103ca03fc133808103da14fc3568113017a039415382d700ca1f0c8f8814902f2370442f8e688103099c07f80c9000201f404092f100b90206048803d093210b40ed84270642071406980c1108a037c02880e500ca485c3e287c30f8e225c8f88807154213142aa85531ae238d4700823705aa46c40d485cf05d60b9c1d5817f030202043d940d3838a034c90b897d136e03ac71740d38216034a133c05d0fba0002078c6dd0dfa1a5c34c80f0846b1bf407840ff80ba00043ee803d00fa024c03287c3112e032402e80010d6608d497480fe846b00f404980650f8647c444b802b00a601440e284c5046a03742e58df0846b00ac029805114bd071636986db1c6903fe07f899d05a9032602e80c9046906ee03e805d03c2079405c80b70a260a9c16b8e0f0d6203b6254916b16f103260768e4300ba39040e2805900fa13f40dd80931b3e00842618e9d019239220ddc05d1c82071400086b300fa06ec2a2923f01ca099a076c05d1c82071401e80010d6601f40f081e503da38fc169853f0d5a02f407282a705ae03b2169c0271c82024c133ce9d25e6393211ace41038a04ea0f6c4f32261071626484d109ae44ea0dfc513038906f62aa8e6e8363088c10b8ab4834f082c55d40f1884218440de40eb8076094c07880650f86225c8f880dd1542474473b40318d6200c2000c00109e20004075805d099219d40d541758a263402000c00101d639140ba805900ba07840f28e73034e386c16b80bd0a7e08b20d3c03d02ea3994358802700fa01740f081e5034e01940bc87c5054e45c42bb80bc834f039408586ad1cfd05d603e805d03c607840f2849b0a8a19d405e923f054e0b5c0728e1b004a05d4718823b003e39cc01a805300aa01946e38dfd0f8a1f0c8ca91f116f2217c44586af1d163a3c41c81a682eb00940728059007601943e287c3232a225c5bc86711126371c089850281db05e470740d381e23712000c0eb00b20174000817501da009c012802301a615940df81e103ca02f416b82671c29034e02e81e103ca034c05e82d71c2a375435e83a7097503b602c807d00ba07840f2823503da039405c86ad016e06c415382d710ce03b498f41ed846a024403e805d03c20794169803d00ca1f148b89195036202f417882a705ae22240f682ee8363144c0d880d285e301f401e80650f86225c3e2919522e2017437e809100b20784308861b03ca02f415382d7111207b44c08e1504761b9424d86bd09761c4c36287430b750b4e03e805d03c20794738853f0d5a044c05e8dc3054e0b5c01b8e1700ca20344444235846a159402c805d04cf140c33a42358aca0164116c4ff027507b6351849700fa076c01e86cd00ca485c3e183db23e2227c26281ed0ef21dec6b682350f6105d603e805d03c20794720803d02ea06ec03287c522e2465411680bd0a2614fc2a28e4323b238fa116c07d00ba0a9c16b88891c1d06ee0f081e505a505d602e81e103ca03940ba80270172151471f417581ca01f402e81e103ca02e435680b70a26151472182a705ae38fc8ec8e0f10ce03b63de8888800303ac02c805d000203940768e4903c2079405c86ad0a8a28f427f8d3881db039402e810b01da1ab474140ed80ba03b4069923e81db01f401393030d4622748b884a90a2648fa000c0eb00fa078c0f08175047603b4000822d1cee1b2c13393030d46227444f917107b612ac03280690b3200d401c81a11bf206541e18e53037647346ef426780fa01740f181e51cc2126c00f8267006a0ee2116c09100fa01740ed81e103ca00f4366921700ca1f143e183db22e246548f8889f098a0bc46b881ed1cd208b42a281c5111107b632786cd0d4607b425485070fa50bc603e805d0ac21554981867705df034c0f081e5034a02e405e811305ae001a069c53f0a8a398a000c23b00fa01740f181e103ca00040018027004a) (ReplayFast.packedGroup 6 0x10bc1bf82d885ab1a0c33f8764846708cc1cf4245889a0912169c2d3197e03145e642d38186031c60342cf889a0dfc32e42cd8a7e161a154c04f04c1099e257854684b30cf4650424585b60dfc21740f98c8603e211bc0990ad631c20b5c44f02d508d638e82fc846710a417041ed870a0b820edc0eb17d1071621c82a8837f11c47d741bb8b1e403a0aac5690e89011e0238154834b112c7bf417f89ce4bb20bcc4530a7905ae321816a82eb09dc9854159886e45020a4c76b21dd051e22481fa826f1b043da412f88963ce2093c6490a95044e27b91608217356c15b40ff8e2219d416c40f9a25607f4041918481e3114c57740eb815e323a071c0b11921037622781fa81a70d3424740d186420c940418878819310dc1e440a18c8e07f2040c5350a82187a037c3b708260ed2020ceb504d63aca01bcf751f1609bc75b40258d764aa2001d0a504b1000600080031b0a000c00080371b0e00946ba8d7f00fa078c30b861b03ca155c26992b71afa08ec0208d830936007c02a8d790bae0b32020cd8709a6049a01bc00100063614000800300de362401284270082411c01b84d903c6079400f914f027501be02e8025085a109c02083250dfa000400183ad0a7e01f435987db062622143898d7b1b0636141538033099a234c2d081468083010411d80370002000c0128d751afe01bc6c682f31b0a078c0f28561136a007a037c04109c20172020c001000600946ba8d7f00fa01746be82ed0082361416a881910e201bc6c484d9115e4b546c692e31b2101be000800300ba00946ba8d7d008236141d6807d0626360c26688af141e3632032c6a309ca0e0a01bc00100060eb402e8037099219d46c184cd1b0900de00180011b0a000400180251aea01f42168617084e186c01b831f00aa35e42eb85cb04022ec201bc05d0002000c6bf80251aea00dc01a807d00ca01546be88af05aa363440c86fd10e2146c96a8d9080cb185c30d8d790bae172c1008bca806f0b9417982ed1b1a13846be40258002000c1d6805d004a044c35640258002000c0128d8500a235e40298d7d1afe01f46c384d30d3e22347368d8c804b000400183ad219a000400183ad00fa185c30881131b0e199c33080251b06137c122402583c6079424d898b003d000e012800300960b3a001c02500fa017421681e1084e00dc2648065009e01b418f806f09420d140978003133a2b9c5a98205174501be213842d00ba009401b8065009e0c7c036804d01ca01f4037809d1c7e37047158df705da06b4573406f8c2e186c2eb8427085a0c7c264807d00ba01bc33a80811ce202846fd85cb1869020601a84c900fa017426984eb1b8636947168e7300fe04bc5a38e7680cb132401580650cea01be0378e7109be3982037c4cd09a6398a01bc02500fa017430b8611006e00ac03286670276078c0f081e500e6244c00f892912a2082c4c64037885a185c213861b00de013c026806d063e175c6188aed01a1009603e805d03c607840f28037099200940158065247e02dc07585130a8a0a9c06980c90476007c17b808111b10326012802b219a0094015805d01d600dc264923f0a8a034c0f281e1016e0a9c289806500fa10b40f18427063e02040648995099d032601b84c900ba00940158065247e15140714081819203740404025806e132403e805d0c2e186c0278071009601342eb80f10126009491f80eb0a8a038c0c340f1884e10b418f8a47140228ac529817b01a303e46f9403780fa01742168617084e186c01b802b0126013c025804d063e175c0688a4701fe39147208df301e2172c54840ff80fa00dc0158093084e013c216804b063e291c068805d134603c452540f99be20bb46db40f1868a027427580a081a300dc015807d00ba04bc0688003884e013c216804b063e000c71340d18056012c213804f085a0c7c4ce80d0806f01740f086170c36079403280b701d619d415380f121a600d4027804b009a175c0c380e3068a1b7436f80370ba20562071c1e503c202dc153923f0a260174075807d01a6037407140f180ba19d407880f900f1037635880dc81f348fc02e81e503c202dc38682a701d6019401a804f00960d1483e803701a503c602e923f03ca078405b870f0ddd03b6059871281d707840f282d7016d038e7308e631c564adc6e040dd806603b2069ce0f1c7e00cc0dd40a18142390a068c093148d00de03e80d100ba07840f280b705ae00da068c61d0c2e184430d8e351cd23a0c73b8137233500de4ce842d084e0c8401b8081019200e4405889701ba2a8407c8dba8193398c07c8dc08103001c07c8db880cb0474356403980661ac45bc40039c8239240258dbd0ac20be4619400180ba000c00085dd03da267a01bc0df14ce26dc4be85611ce1009607286ad0125000e02e8001004a034c0f6800301921acc03e8e61006e00ac0498015002600d403287c50f8645c444b803900a638b406e8e770dfa1b7434d8727046a0b94389817504b100e6001805d000200940f68e61006e034c049807d005600d403287c3112e1acc3ee8e7701a2129a01bc07d00ba07840f2853f0d5a044c05e80e51b860b5c01b80ff1c2d009600180c9000201f402e81e3084207940408e71021603ac11d87db1c2e00940788e770292398407f8035006e00e400f8dc31bf243340718f7d1ede)) (q (ReplayFast.packedGroup 6 0x164c006468b8bfa24da228c451241d0c4e189868b0e9d0e6635a86b90731217e42f8b130bda346a42fc5f70bc22c523e9c5eb0bea3032228c221042a2cf2208c45108221e3a081c7d31e8e040c0868ea689a3134442f8277051a3b5a42fc4d11db609cc77946458c8a151a427c5fd1a050d865df8c170e162ffa006c361001921263888848871f0e341c748498b720e542db484792ae082c4984845842e088c49147ef8c4e18a43118b98836311343f741a78362069c0d88ad5043a2d0a0d8c2290361069e10881a6902b1af425d47f78fee205241cc5ff0bd617d4597483186be4cd21e9c831108a20e4138828907a52116418829104f60f4a41ccec904fa4052418c831107209b414283d29073426c1378ef29063410c80e82791d9920ae214841f073d206e40d908f21220a4476a481b90363ba413d8ee2903709f413c90b6900f17ac2fa8d1a8fcf34bc50f8223042e28523f0c7e70fc10e3e388838f0b791fd622781e105ef454c17b842e8fc31fd43f0880718451fd663c8c2f067629923f3c7e70fe92066345867f0e9d205e1b18ffc83ab012c0ea433f866e0cfc5d140a1816202822b0c73b0e16158240acba9178a0cb45de480d901a292410a8ba8901b085c1158a2a9013118c45a4807865a0cc452448058cb6490c4028211045228d2402c9ff042e281a3fbc7f717460cbc5d047f786660ce45dc47f59cfa296419c8a468fcf0cf419b833f183d0e1e3858441070d1f8619a832d14b91f7e32181788f1300440b947258ca2060410146978d2e1a143aa40d388da034a373cf5103d23f42069c44701a50bf6196829905f914f663983f5167112ae201849089331844373807c879b2f041028afe8797090c53042578e7a14f20bec17d04ad0c1e1098bdc85ff063c12f83d885a731341098bb282fb11b40be8fb324a105f623687c70892123c24c83df05fe11b460c8d57018a1e2432c91c90f3e1c743ac817d068e0b4a0bec46d05fe30646ab80c509320f7c3e3844924a21e2432c879f239233940a38d610e7e03940f0817d22a60d4c3d887230e4a0eac38d824b1f0905f606f817d060e4834929879c85ff1d1c24c840305fd0c261e5830885ff2ce42f88d6685a712ac66282d318e630641e68cfd19ca119c17f835d077622d23edc25b085d0eae0f083aa8f131e2467e43ab8c920eaa3c4cc1919ca3fbc6b347458f121d1467347898e7a1e220ddc64303751f5e32181fc89331f1c22487e484af349c1098c18802f005c1b28256879b331424c8c72827b0f3409e47d39e8e3aac0808ee68f9f1f3c08181091d511f3e7a780fb1de1036600b801101b11f2e32c8ffe827b04f43e4c73306d11f1e07291fc8c5f10ec317463384863132317c62f0c651ef613082a900aa073a3ddc1f70e82051440047b58f6a087c1098b4a8f6b2e041038bee8f6709f484b47b198e6090c65047898e76337a2afc55f10561e223bfc3f319c90de621983788ef710dc3c14779887a1e123b3cd6b0ceb19d4650474b88aa10ba3a4c05903a11d1639f8d628e871d8c95347378e6a164c1b4472986ba0dda390c7410c5a053c40046a182a21a82387c36507ad1c367c088488df713242c446e78e123f021dcc47107711b7612986d981820c7a36ac29b05b61b2e35c8250860722e48a542ff8606105417f46c98d6a1bc434587508d8b1ae416e46af82a23f0a175c6e105d51ab631a8151164d1aa61318ad70f451a9635a87508d431fdc1bc453d8c6a200226ec0e105b512ae25584dd186d1236228853d09191a7e20281a48d231af428040e79e86039c7c74689886a0af2192c3250642014c866467d801e02ea33dc4510e9619043c74677889e05942b146758e16352a339c2a1015a4cc2155c2ab0efd19c635c86b5073919be34886890ec9198635d87148cbb1b9c3b2464f847a08ec19045dda4ea1dfa2e8c6590f45173e85c9029056a3d0a2dad275057d169e192831f0b4b1b9490e45958f4e11b41a9848e8aef18fc8d0453d8a7a049a2bac5fb1ab908d612982348ae71cec2b045638ac6093c1cb454b90ee49d42a5456991720f222b1c3970d860e6a2b0c441057a49d43c24557996a22e22a9c4410791152e04c870b05750a96152842e856f0a6415b4541850e42421e9ced71d8a0a1c76d429587a60a541eb453f8c1616e229ec3911a8114e63248d4107221e3a270c4e1206229fc77444e189c209f414490128a6b063c62a40e781ce3b8a291cd610bf62ce227fceef212e09bc81d44e19d8e09c476a44dd866a3312268c28b051e09d484d44cf9e220a0c76944c39dc23bbc13b8f1087a70d7c1e94301a3f60c02255c33518e5129e3a7839e87b70f6c77042338d661ad4119449984aa33f224bc6f123f61b7c3ce4385870a10ba215cad704c61e72213c04f24390fa6131826100aa176a1edced304e23c421dcc7630f450ede0b4839c876b1c948dd43ab91d647021d4c04b00a207420adc2a1085d055e0c885da800b056c0028156874f076462b81d28743163c93f423790ee158c11b438384820e5a17dc41705f50dfe02a826484cf18fc13342378c621c2c11b43438cfe4c5218cc15f003d0c4e1278398861f27dc4fa869a85ef0d8400f42f382d63472178c32105d60c92152c50b0a1a0a92177c2a10651054e308861d02a61532175c05324390b9e92a81fc85af) (q (ReplayFast.packedGroup 6 0x112424546978de2453a349c9630bc22582345c96b0416252a330c1e10c8e23aa2dfc63f0b7d12b6236842e86f70284501837a893f090c19c9028893b0abc0f8449b8f4e124224ac7a720a90dee38b8cc88683115c0ff41f98c8e07e2176c73b04c909a681b902304ea3b42132c4371689092621e914910a5091e03981d8830b185c334417588da228209ac13501f6041c7a541359dd6040475740e981d203bc75741319d7a03ec791403f915200fa03fc1e1093d01de1a39168808702d438a403f807e00544eb88fb042625aa01fc49b0052160427d40159f6e18f400a896b040e252a00ac7a90cda00544ed858111f500b632a85d6805304ec00ac4c90d1a1a14377849b008600541a2849d11d1005600a85fd0c02246a00ac029002a13642668043118e13243468685093600b408b811d0dea3e7c7ac85fd12ce17e410089f1200a051c0e3894703d23f5a017c6590bad00b637d8042805300a40178029005a18dc2fc89cc805b132434686850936229c37783448037431481682b51e89005645b801b0936132400a88c70052010c1a28079093643cc264868d0d0a00540908117023a42fc7ce8f5700f600b4826825111ba428c13b82ed12f225cc01cc405103500b624d90bf0d1a00541418269055e25e4405896f112e111c0ba86ff243a428a00dc8c70992005403d84e509360d1402188c709921a343428015005a438c00d80790242430c13f827320be2374853401b89ca126c1a280430052231c3468685002a006c82f80390242045c8618fa312f2094446e8d37214e0bb44b9403388d6482a00dc4e5118e00b4871801b214e00a402180330073231c264801500f100ce3468015024204748618f5b12f20994157907312dd00b62728043118e132400a8079024200b4861402f8bfa274a016c117023a00b200dc0330d6213940218029118e132400a801b101e204441791970bf212b401790c300f2018407281171eb63e8c1578340805f144c24d83450086231c09088d8803700cc35884e50086231c2648693007200bc4328249054e3f64885836b00ee430c090801b1eb6091c88486610f0e23a200dc01b007d01de00a813500c23d6a021c8b711be133427284df220900fe05b81670d2d00a601f837b11da126c45b8345093a1bec24a84d9007e231c264868d0d0a126c09080290dde11e4860402989921a3434280290de62382014c015118e132403d81a1023a045c09080e5092a136401f8685093622dc17492c321823e7c7ac90051fae010c03f85cb040204c40f480770052061482887f3049e1f548d34495807e23b446384c90d0a005424d8e61092a127403c807b00c2048408b87af1eae42fc7ce90db05d24b0c8018fd503d201dc8268251191e1a2c4a347af8936048423c90be892b00fc1bdc4c9116a237a01fc03f09be139426688ed118e132424d88b5068a441424e81210b1100fe46384c9002a01e426684e509921a34342803f08f21bbc861403f89be139426684c90d1a1a1401f86f5220900fe01f84e5099a22dc861403f918e047408b84e5099a132447788b7005b3e8c7ad807f005a1a1424a801500f60ba496190091fb20dec01f813103d201dc3f5905f0f5e094464788c891df139426684c90d1a1a1437790e291db22dc474c49b11d2133426c90fe91d3126c87b84e52219238624d88e1099a136486f48e18936438c27290da91bf126c46f90f309d643c246fc4d909a643e246cc4c90b1612741c048c78936231c45b88d589b613c427390f291a7196430f48cf899a136477d48c78d0a1a3426488cf099a231a467c6850d1a132424d8ef709b21bbc77d48cd89ca3c0a463c4e50dde3c0a24fc63d114d127624e849f0cc6199430f48b7899222d634686850ddd0e961a583a4916717fc48f48af893613ec454c68d0d0a1bc2453c65711d51c7e108820b15911aae5c88c03041234321dec3bd0e3d14fe33f9128829f053c0a58b5c829b30ec5aa814d15d100c62c7853f141100be1b7802f049200c435590f3013a4422401c5ef0bf230323ecc6eb17691e2e2dc8aeb0b751b4636884d309d640241008fa28da31b441008fa509b23e82368d00b09b2401a353c9e912ca032c4dc44e990061b420dacc730dd634fa0d1c63b0f15028e02681a2800709f401d8002800b03ec0f481b5014600148ba87d8859713a4165451d834e2b1c28e820f040a2e0228ecbef04362d2a252c6a70b421474252478b88961e2a309c6370c252296360887c914305bc7d98172913f2acc3858a9a901b11240fb46cf94c6295c19c8a8a80071b3c00142d3901a0b4c52a489d913a136c2769106913b3c2c2698f069133416c2d0908c8f631ec4672489384da3b623ebc4490fad223e30c860f0b6d223664d870b1a8d222e32a8a088a7b14f4672488991123b3c77a826d1db92226444828504f2407a444d04504de4272442c28b050a40ca440c1210921184e2db86130cd11e2e3d5878a90fb18dc897487b88961eac247487987c211ea392c4650e4921c621680010e12108416f464f88823b022cec62b0b39034632780d0821710e4085484788a62882422c845108d057e00780bc801b057c0064815801e02da2a2c54510291c1e43485d485470a8c383486782ca07623a7c2390e9d2186324878e9037111491c44d189a2206a3a7c23d05b51ae63848000801b) (ReplayFast.packedGroup 6 0x1a643a8836f11311abe34a8687047608e435746eb8d2a1a1c11d823912ea1abe38a8888893b112422284310f5e271434386990ea2226447e86870d321d4411d8239093a25b4134c26911e642541378eec893b1a1c34c87510922100c1ef849d132625dc31a835d0f0a22e445f883d106e1abc4c3894f041622cc3758e9513111ebe22484450d0e1a643a887af125e22664958905093a249a3d7c6870d1e228c378823b047222643d784e09147228c4834899888a1a1c34c8751003a11240b68239113225d44c9890702961cf47e44899888a1a1c34c8751003a11240b6823b0472244c13488e90296238a24ec23b04721272375c23b0472270c47d898b093b090c13441b78002454c4878449088a10c43478687003a1a6411c81b7090a127437587510dea454427c80730cda05b447188f70b7a226448c88fb131625140a582431f91226611c8909043a249c44c893e921308e448389151133090c44c48f7921624aa375c00122a61114224890f086206dc242849d11ee2424375490b9352087448546eb935e25b4343823b003a1a643a8873d0dd601cc0b688e71f963f3c13b8fdc8dd725b44cd86eb223d24261ef86870d321d444848073039a12ac4868927132625dc31a835d0e7a1e1445c88bf107a20dc35789870b7a12dc835858f131222cc4a74911847608e448849098d0e1a643a8823b003a08e40b68909120e23a41218911922240da484c909048606e4489c23b04723eec7dc82771f8924361218697847608e434b48f7888a25d434a868711c601cc4de86eb0e2a08ec11c9077215609ac86548e3888a1124497890d040a255246dc14b1291127624e88da91af238c343823b0d3208e446b82430ea223dc81d8911a0f609dc811449d91c61a1c34c82390ea2235c12188f7211906de0db88e311ae0fdc1b84373a08a42e41578f52836f06dc1b8c3710d2a1a1c11d82390e2a411484e826b21710dc634a86870d3225d44c987510e7a1c5487541b78d2a1a1c11d8239036e1504493899312da0dbe52688c30f7e1c544c9863512ea1a1c34c82390e7a1d44868908306de12720dbc6950d1e1a1c34c87150d4a26c400e816d06e208e40db890d06de0dcc841437184720dc40e1890c86e33f4c7f083711f8d243e0009153088a112400c80e5016e1a1c34c87511222243c08088fd1ed5244634a86870e29243e34386990ea223f486849058e7a2532480c0130032078405b802a91ff08f411f84470e9e1ae421748fd938a1cf44fd48fb93861cf44fc48f791fa1cf44714845908a43b44a248f3850209ac76f4689837207040e18ec2882b230446288270f821a2420a847a8177114c05d48f188ba092244ac639112923be34a8687016a114c389874e826325a4103894881d303a409848cb91de082410988ca91df24c410388e491db078422b915291d7266439e89ae91d3243439e892091cf2664485814b125523864ba873d1325237e4e3873f13e5236639d89be91931db43b490ea913f227c53148c780021c2457e48b7919e3bda05cc00f017122ce0c083e70eb6119489c484b8eee18b442548a988c22f9a28acbe70a2a33f4459821719dd145628a8a81116633bc1098be68a5f0cbc8fb45158a2a2c3431e92610b0218046794515858a320c31e88a919f207ec648816701c6115c0488cf519fe33dc31888770e16141c46088750a5a14bc2b284a10a2922a67fc8ccb1152406245ac6b522e522ce459814719f23efc45a48b3961a22cc3d48be7116e2c34106821115023c9c67e48b7828e33e42fa85e519fa204467d46e38dc61e7a45ac5f519f922ce2ff8cfc8ebf1d843af869a915f195c3d4846d0f3d22a63d287a90cae33fc6778853118221d45f3820904262ddc540863d058a320c31686670aca15fc2c08cf719ea33cc283870b0946149a408c655202d1e360be88f48dfb26244d2824313811356038801e810713542b792192621005604180148dc71b8c3c686fd1021229e32a90748cd718e42bf866a9143062c0c785f685eb151425d86c10f1d005600a82f48823005420842f7802a0bda3fac0150fe90c6600a831881f3005407c40d1802a0342078c01501e1221600a918290cb00545c341db802a076a417c0151421181600a8604902300548e0469b802a1a6a00fc015003d203e08b914c879b33a4640870b19b500fe01f83cd16c51bbe273813a8ba311b42e843978852107c1cb45f7802a02a400f414f802a4af20a6c14f029913a627485f718d217b463345f78bee179c63744e995e62bdc2f08af4813f0ce464a407f802a027a01fc03f167e0874567403f8416084455c4015802a01fc4fb86ef042e25aa00ac015007e13a2405c6570f351fce32c8a088df719642ea46ef802a275a349c3ff23591a2e05782d880531e9c8e44015802a27dc01488b285171a2c819904505163b3a345c68b1dea0a0485c468b910a09fc775468587b609bc14490ae8a8334f42a0827f050609ac84d45418df609b42a04661880a3ff2014c685005200544fb868b028e27dc34585870cc2196437786928f3b11b43ce47eb8396176a3eac4490dfd00a645780288a9302cc2a4404380861c4a3d7c28104d60a0c76d46fba11e09c485b46f3880641ca34bd03b0d1b41fc13b9026835738dc0d588e680670d1c019468580521a3434280730d2d1bbe10a88fa8d63)))) (q (q (ReplayFast.packedGroup 6 0x8ec00c806101da004c270406193aa007617c801908fe0072009c37b039a11d417c80130f5a149432b863d2536199c08e80610af602ea1bdc475039a35041bd82f881db263c19c80ec893b0a04770430f84ea3b4a020c04104ea0a047b942f9931e0064347868709390ad62be812c836f18f494041319fea02de05b90ab04de3c3205bc28904e23b7203ec44f014100664c7801900fa1bf4253407d80321bd44c74019826200641a686870d2a06dc38a89ab069626ec4f6868f0e4e08e4090811502360be4187807d0d32156c89182b5211101f6098811b024200641a686870d2a263c0db8715090e120425384ad0c3a01f42a680b68d333ed415a8f88894f129c00c430f8262046c08a8019061e3c946ca84a7890e12048a9430f826200641a589bb13da032c4b442f9847608e4003830f056a3c7c7b182f91e810c3e88a90a905f23e9a0dbc1b70033275400c86eb13e9006658b89d502621a543478687047a004c34c82390032263c38b830f0a4a0b141a88715135611cc3fa84a7138a23f4121875121051c5e4ea86eb842e25a2253c0b712d21a1c34a871504121bac4a480b1094d1bf611d823906e208ba37ac68f0d0e08e411d86f107b51bae4d589f5114625a410b820b13aa350c4a44685888221dc385885087b71a141ed902704fa41fa256c61122a502ee31e8019225602ec94d413191f204c44ea821312d104c647c84ad02611b8e18885308da322fc46288370f82323235cc3f7209112b622481e109591abe1f982648d4f22148c5469795ae098c3cd40258f0e0092304c6310a0e1822349c0870a661c02345c1e10cb2163c3ae81ba8cf7115c43045bb8cb216ea327c0eb108d191626d88ce894b137c25245bb83261d0a2dcc091118d151e23486928a7318dc3f644e98d6a49aa25cc51516ed11463bb864e802f078c00b40298cb2112c23687a70dc600a219bc5910b7108fe1b2818b24b903b619589ab047e0cdc4d5832b11de12e407684510c8a26ea25cc447065623bc2a14337935608f411c832b0a720cdc2748542847f115425c823e866f14e419b89d488a3232c2928956847f08f411f84510e9514e6223832b0e9e1c2400084ad847a08fc2564337866e23e2274c4530d1503b634a8687047a08e416c80ed0e9d1266274849888a3263c347868708a21276378823b0d2e123c84b8271219d123e1358283215d114620d81b708a21a543438699093a123c3248a0301421c5c3c785390eaa07ec2074499920624c2247c1b706f71e9442241b78f4e06da00ec8ff003906de22584510d2a1a1c11e823f06f611b4217848f0c22185c24c834d1f821c5c4a789270cd606da1bdc4510d2a1a1c1bd445191f2114458b80e50a8d0de61f0835d06f111462dd84508c8b11ac1a388fe88a32c5c07284510f4e1e32228c46d0f4e112c8a980e5093211422ddc46d11d9151e2a3895711a208ac4b245478a8e085c10a88e48a8f274410988f48a872754292c949041225a2274c91d043625220c2c611030912e635c874e894f15fc44a436f8cae1d4a1a0c35d0e410656324834082df0a648fc401d88da007205bc8a3135501ee2c08752803b08ec11e8013047e02dc225842f000200ac4808709025e05bc33d837106de122c08783ff063e0074202807a803b004c015810f0c2e186c11d801d00e606542eb883909d21a9c292436f847608e407989870bea262a0b7c0b711da0064009823d047e112c217802b017a184400087090f1e240430e868f0d0e1a643aa816f226a15f4257864482df02dc4768019002608f411f844b085e00ac05e890113560004384812f11da08ec11c816f01e6249c4a781b78416262a0b7c2390002112c24586110e121e3c34386990eaa004c015861d0c2e043c08e8645095e04ec0b781cb14121b440c389550486253a0b7c01300f502de34386990d5e15040b784450892121405b875111b223f448e8fe711b6271205bc6af0a8205bc224844511b212144d581b70d1e1a1c34c8751016e0dbc2de9151094e12dc03984f511ae19b43e387af0442253205bc6870d321d44347823900321e1405b80730dea263c4e282431221129e0b784450d0e1a642a084850ea21abc22489ab036e004c11c84a71bd6047425c44a78d0e1a643a882390cda129c2a184b8894f1a1c34c87510396236411c84a7097323f43c244a78d1e45443438239003202dc0878073097216ec2c781870dfa04ec36885e912c905be2a086af036e1c24343823d00261a6411f8019085e186c30881e10c3a00ac48080bd023a151c0b788d90ea2129c039906b0971129e34386990ea20784384861d1202004c015811d0c22006405e85470dd6078446c88e90476004c11c807b11c241a40dc8dd882df1a1c009801d0d3208fc11c840500f612bc0b784a691b300740e6816c914727ec3d7c70b13c91e163c282b5056640da3c2cf3b05623d32357c1b70d5e1ebc3c248999e7e3a9c1378f2a8f5f11143d7868704761a6411c875104d225b486b82b121191ebe11d823911d6238427f82b11da609d481347858d5e123a375c01d03c205b411c8e4b1bd2388415888e68d5f08f411f86af085e08e411d80f3131d1abe2428541931e127611c823b0a820dc634786870de10dbe46f873d11b106de00091530862111422481b7093a12141b886af12da264c37586950d0e) (q (ReplayFast.packedGroup 6 0x87606a80d70031058e0b5834b08d61ac40f0858f0c861f5c0b188d3014a3cbc06b8701064505c61a5829b02e224120b1c4490fae058c0a74171815e0b5a00bc017164a005c1088c02802f2454372891d043a005c01486490721005e10e8ae1043a0e4400b816b07dd005e48e821d0722005c23381df167618943bb8b0d161610f41ae83e710b61cf440088b9028a016c4068299015e2c0200bc46d0ec60ee41688b3b0c4a1ddc23381df08920784585843d10b622e43c6801716020a6402d835b085e15e440687d702e11e363ef83ef8bea2cca1c8c71f15c10e1e39e8386843b247410e8211072200a43248b4c8723084460e891d0422248c492878d119e05ac5f38c11176a0fbc39d825507221c645e1870b065a4274859848921250bf623182fc87232f9c224846d069a02bc358880d0722233c5da838d04aa148484a90ad0506408a3c6c62517ce2f7c1f7834106ba1cf4608878d100124963b183b905a208445ef89250e322f0c14c870b124e0cac34282431769249e5e18bdf176a092c121832d2065249610887df1121248e1088919843a2d3217ec25505f9245632d9251118d24162248a209037192401447058e9a16f2372c5ff16091b16221890487d30fa428842d188da0ffc36282d10dca0dfa304cab715e6054457443e98e0a10ba069c7a701a501063bb8608806f010401b439392320fa21c2c393070907b622681ec8ebb06343ae4075809601d226bc34710351146072891485af41cc14d846b068e21c422382d6882b0fcc2284021886a1052002c021000905360d0814c837b135c0de423988ae08e2490c45f08c22f3a48fc5ff15c10a7e14e829f0a211eee1f0835d0f7514be21a852e923b247410b822915c124762ff8b188547143c15147378e6e234a48dd23f10e11a5e32c87470d2d246699483c30bb52216144903a8f931f2444240ff8e2203fc16d4917851e09d48574911851e0a0483f451b92221bc21cfc6bb073d0c9e28d8326922b48fc04949138e7e304a362c7630a8d15060c985408d671acc36249118dbe176a487c60d0c16175a1dcc6590771243628184fd0d6e47ea485c6b725e523fe14e808e8e270b7c47f87129203030c4804909885e1cdc3e485d8920f425c86782712075224e00388931de209bc84c4893850a224a482c43d16e501de1a3829b088e22c403b45cd8cfe1732481c61b0e6d24060628cc28a6f14dc16e48ff85be1afc16c47378e6e10ba208c29d08211de674c877891fb13c42728ef891f717d468f48f391f623cc5f548fb818a031c5e248f98dbe140a47bc5f5172d0f663b183d891eb18a43118b7e91e7030c65548ef8a0623b627e86b7097501ae14d806a91d71c4435b83d291d319fc341868106d2474a473c0c3018a32ea472c5f51959238e9398cd70e76333a46fc8df0375033630680cc91c317d45434717a07a49a438b48df95d60e820f6c42903d9236e365819d0a012366417808e8b6f067407085b691af02ac450c191114121660c885d68b37166c42c91fe90130fb440448d187c60d7412a83ae919f2b5c13185d08b37088442c82151699149e283859b0a4d232e39d873d17b522860c6801890b3228442c88c794820844509485990b222840a3904a914706340ae81d29143228432d9250914321640a38895842a22462fa8c10910b20bc217486580320dec806485990b2218410b8a4090c32a2c42cc22b042a2fc2290c2d905ba1acc29048478bea2832208c0ab011e183c208434187ca0d0232ec5f51a41127624e90268aeb20e42ba8b34879f0f3c399865c908b21144238aac89bb0d1c14d844700ee0b6435f8a25033a16f21dfc3bf09b9214631c8fb6908f081c60a4845908a211c7df8b9a909b02440854847955a348c1098c14908b359c5568215182920c63a7916e8fdb17d46af4039868e00e20a1c14300311f1e31687410ef11ebe27985b68f370d74404478f85c6359a3c6c1451bdd1abe39e86ae8ce719cc00c47878e8218b45fb478588963de23afc7ad02f907fe22980af03fd0de68a283788e2b1d2c37846fd8a760bd20cac71522661bf40ca475d8322458c3a7c0ad00311d2e35a86b30cf51d0e0b2800d191e053c0c8872180da074238bc643225d1c5699b8b570cf51bf62a2867a8deb1eb43cf46eb8316063c0a746bd8806069217ac4570c920bd40ca813709761af433d46a7828a07e234dc25500dd1a6631b8fb68d2b17bc09d468f8c761eac3344687953a1e9469d46058c72216433345f78e7a0fcc31882648a530d7c20081be898f131c29445698cae150a2adc84d0ad1150e31c91888a831d8c2ed453f8f5219a2292c525018e030c6044525998203145e744d58f220ca2256c15d029d129e137828521411266150808e8823114c0fe440f8c5a0f8c595440d884645521d5ca031fe214fc6644075821e01d2009c0130d4d00a60098028802b004c00a437b802613521b8c01311410c66009875e829f004c0a742f9802617da11ec013082108ee00983188473004c1d540f9802603e20edc013110903c6009886481db004c0ed40bb802603c2030c0131121007e0098604803b004c34d4019803e004e00c8013003a103c030823d017603b40f0883081db0064009801d093102ee00c8013003a103c227854280c3006400e840d0027004c00cc0190a81004e1b8898f0472) (ReplayFast.packedGroup 6 0x8845204015802a075a39ac891010311b48ab8fb302d2102c04043838d060e0c00b8d430e4f24645704383a4020be60b58890857f22e4460805b104e0d6c1c182be81031964006858f0c7e05a48c0885900320be40f280808e1f032c0618aa28e07189c3148b4e825304a440e812c8dcb18a43118b488d3701f434d46a18c4e188c609469b900a2e143f346838b361a6c10b8c150d36088c10b868316991a6e5f88d2304162e0c341c44f01421d0c00b45dd8bea326a2abc55719490ad603982b48aaf1b942ee8557179e082c5b5840502ca203423686b10b6b046c43345578b6a051c2ab821514d9177637285dd042e088c5a080dd0aad17765e2820b16ce05ac47245b58b6a082c10a8a1a8b6b2d041108a2e8aaf17d45e4452380fa147224bcc8119b621dc674440b891204840ec43698e6a0da21e4c097012a31fa1dec73b16dd0dfe5cf8b6509722e5c5b082990882118c19682550aae0f22193c5eb109d0ae62f58b9a856f0cbc5b242ab82d6211a154c6350eee10e404d82a910ee22e4461805b0f7e3b2a148c35d0872215c14888350e5109c621c8d5b04e10aa6385809b0b6a21da148c77710aa215c02d88bb0555050e0e68142850b092c814427b90a61d040a88f6c80bb339413d834b00ba350c1a6843f194235ac3d88cc518e62e7421c86350e7a216c45f88c1106e209c7b881e9056d09ee13d8d2684fb062c387427b99ca09ec21f8d6a84f70174195827d18e6249413d427d88c2306213dcc191ac2248c1048b3901c62e72138c5dd057102de05b8ed120f609f4811426f883a4822136c13703a102de05b827105123b7a05bd0ad04de3c3a02ec43f0d420d341a587190ece017463980b70496046c08a812104da06bc08987b10ece1c6479b800720a6147c6a5426d84964a9415483b90f62061a0d7c1af04f60a1c13690aa84f741dc13d901e835f43948228271213902de350834d016e11dc02e843f0e321d9c1a588890dc20dfc23b843f0ece1c643d890451d9e3fdc0d781d70d3502de02e843f0d420d343b3871918e6092c05b41a9920a06a413d82911db906a685582791e1902de05b81a9050a0a1c78641a99dea0a2487240b7a08a41dc1488ece80bb10fc350834d0ece1c64236834b09121ec402e8477016e045409081871eee0c9c3408496816f11b476784970d0619fc34087270f3a3ddc3b283c708063fdc0d4852c80bb10fc350834d069612243d88c7309061d9c38c805d0496046c08a8121030e1d1c2058073039a06d440691111fb63d940f4852280bb017423688fd016e4ca41de879d0e0648ca47ec42b016f02dc1258ff489cf24a447e84e69253137c27584ed1df51a8635089239a4e083c60c4905a1ca3bd413e909c89b33c2426c8f008d0b0a6434246ff978224a45ee43339a4e0ccc6624575834215d221fc43f01a61bfa14fc29f0c3d1bfe4828d268af3063c0c580f08acf01540eb455f869a1bfa2a6c3b90a5216ec160834f0e4d151e06a902486cb0d940b08a8284c7425c13190d88a472e3c5c9856717110be617c854c887f2414693846d0f4e10fc82a8fb30a4510fe4828d271fd231cc67283f70f622414693844b0f4e157c6508579173a10fc236832b0696331414c85470636306467e842b06ba095470587d08a8f24146938579173a2ce41028c1887330ffc1af83990de24ba436f85468aeb17c42ba49059832248c6a58ff1120924a61218bb2924f01cc2be8124873708ec1cd454d8a9a143400c40638992018a491c9231831093622b86491a9e0932491c4750a26083c350464f86920a6c327483988022452350c6a11a951dee05380f1114201b40eb46a18ef6349a317c43b0c5e1cfc3504235832608d23ddc2c1235d1dee29688390ef630644918cfd1ad618c43dd8904924b0fc41244923924630623ddc7df08a603ac0578d610f763392491c7ad120a1d1c6b387df116f17946b0477b90721d9c6508c1908c235ac31884350ef623143e088b6923b01b400c491586be19da41cc839122a3062199c33318e524565018904907314b460c8839120b08245ce48398c9244f465c8ce51ac20fcc39f8838916f0fe46394839994220e419c8c729073192489e8ce51a82051460c8461194210d423d8857106a1ec41be4809841230623c7c649227a32e46648c59024d14b659c852d0d361e3a347c6550d1d1e3e7df82198432284a0c1c63703051a6e2968fcd1671156e2c6855a87f30ce41fc847a8a5b2ce42968809058a1e3c570452d964a1a6c59c8b0115c21e3c31e8b1908c21c2c21b863110ee22fc460883710ea2cb428392630aca14b404881fd2536113c0a28b0b0e7a0fcc55e4809a4be284a34dc69b16711e3e58c820915911a6e58b8b3a85f70fb412a869b1012080417d478d88c2077c1ae84148af31e9c2bc47018c6230922f6c32500ed139e87c84e71e110eee46a88b6873f14dc214839e85fb0eec17e43dd802e196c2f6878e846b11c43d1823507b915e6236848d04b50ade19682b687df209c15f43ab97860ce45da4397802e20e2164c88d1ac9096e224846d03c21e9c6648d4122c620ec0d283ab25f60b243ce842f24ca096a161c2c3072d0b8e00b82e285a30a841684017802e247a0b1c1451aa5005e2ff8017042e2c6200bc59b0bfe1c7c00b85f502c62cca1c8cbc30e163072168c46f245d))) (q (ReplayFast.packedGroup 6 0x1cc2be84af09f900a6058825b028e2e7c12d80b1028e190401482b8821702c412d8147021608820a7c8c90015042e1c384390162096c0a38017169a2ed43148243048e2f3c196845b07ee053c60e873d10b622fc4608837104e0df40f4810a829f2f3c5da846d08961e9c18d8be70856053a123cbb5048610e41a58fe9183a1cf442d83f7117e20dc1f8837d17ce0514201824b048e0d8222dc01704950d865fd86f70fb2410a12dc5dd112a096c82542cda2c6350432487a7034a1e1466481cd0582151416687150a0908863468220802b00540ec425b8162005c22d8d4304b61c6c38c824b0bea3594670888d06c1116e448820b11ed0fe639e844104860fdc1f8837709720d6c20181be87bb1cfc6b2436198d61cf4193c2432105053e12a90268163053c0588c8685eb128c68342718bea116a058c14f10c2053c05883dd002e196c17a877d095a1c2c19383610e36238c1384327829e0bd4256832700e621dc4608875117220f438583dd002e201c0b391b503a20244375815519d62fac66688b31a250bd60a783dd092a0bd41b0865c85eb12540a780b107ba32e417a83f8895b053c0588d0c892b053c2f98672891b031468c445b950e08545f644358e1634aa1f8c439048616d20a7c217029e2f0a1b0c167095a46d405288a0829f085c24a821707ba10d41b0845b029e1232138c7190f5a449a0a7c877117e20dc385814f095a17d45d783f30e7a0ce41218270829f21dc46287c1031a064c0c8814f19220fc45d78be308ba0be21f8c877117e20dc1f88560895b059c2c781fb236a074c0e8841d014a01b40a1448d891a307222dc48d086a0d8400b8ba517c221dc46287c10cb60be422d845d17a619643b186f4891b085c1ee8361197202c424682f59a82458c256806d19720bd42b644358162085c60143f18e8210d419c824307e20ddc20982488adb055c28087610e290de61bc85e886c302c41ee856d02ce18942f985eb236a024410b8c1706c221dc460887502aa3012312c0b10bd6085c5ff462386ca059c8da86eb0e42053a2f9c3dd197215b22f4c45d10f117861fb83768b6b0f8c39440b18b6a02c42f08215151517865f885b58162127e10b849584562902058c3dd01c602c447d43f9827617cc68f40b187ba038c7f882170d42028421881f902ba05140588017092a08743fb849f07f230445ef874107e61b4224fc2171839125610b8927091b04ec2f98c1087f3005c465878086cb062c1b243dd891a0e5a1cec3f1093d0e1e00b8bde8707141c1c342a985320774154416f90a6118c1ae816e86ff0cbc35742bd9a460ade2f28d1e844f0adc5b54017802e18a43118625057a0dfc1c1816b00fa0e74113821114750e7656d821514190e0e00b82bd073a0f741c182110e050f7632d84950a390e7631186290dca0844561437f87ba2afc0b58b22857b005c310913d0c52189c15e837f073a12545cf439d802e188489e862917050dfe3f7837f11e90af600b8621227a11d4155c217072d005e15582bd100a0af41ce83dd002e2b821cec2bd0556196c29142bd802e0af41ce816b0e861f4a1cec2ab002e0e5e5a6822317e1057e0af919101790be621a83f885570aac00b891e8557005c202836b057a34dc1558080857b0af400b82f8857b005c11042ab8b8617a43e9913700e604ea00bc20b0422085c15582bd15761a6c0b5801710bd0af610b82bd02d60aac10a864502d6238215ec48d0557084410a82bd0e3e05ac1558d43072d0af6236840522ae0af41ce81650b6a20321cec2bd073a0dac69b8081080a082c5cb8169048e17a409d439d86d60af469b85e101010af610a82bd0d1a05ac55342bd880a1a3448a868d170a0594406867d01220854341889f0e3207842cc846d22ae0cac202869f14c611043c188c1104e0aec12082bd073a20642228297085e0d8c90e8671035e295a34fc683042a2aca346c20b042a28a2341c21704220dfc3418cd916311a0e1bf848d8416085c5c1437f86d611b40d287a7080a12341bf883b24010a9630e82a48ce717ac69246458e86201a2b6c5eb0fd915862fa8bae85a30d7c29a823b03ca0b422abc563049e205a286c0bf011d02a615080d50a1a02a404744cf8616097c339448f920e1a34247890687770eec46a86451199130e2618911099d130e86788851ddd102e26189170f66433a1c4c28318590e0e313862915950dfe2f5808181021a0c2ab8c1504220854556837f069a4a3c59b437f982a082c108846703be111459b840506fe327c6b48b9b0eee2e140b28c8f1a9202441c4437f982a084434f8b3681031a0c2ab80810706082c2cd8513002e10143b2846d0cb214a40d291570d520d3438c8b6116ca12e43f4837e87130a6439a43838a26005c20284450b360e0c1a68bf487070e0c2cd8513002e10143b2846d1f66455c195856102d244dc2058247023604ec37b856d0fb20e247af45619786189414c8b4d013630742b08c108e6b21dc220870b057d0e0e289869f002d0206341855707061cd410a820b080a020454d876517210dfe12a83ed2139020610a820b170a28a42369157069a02045c28405034a14a4105837f01962e523b2c00d02ca323c052814f114201b40e7473587061a0c39a80171a861c7a39ac211042a284a1c1c68307061d9439a8c028ecb300c5c28221969a) (q (ReplayFast.packedGroup 6 0x5c085877d05e6051c38d87450086092c22f820b02fa09c419d8243206e122435c410b802e010c17981470216191c7fd8141034a1e9c16681cd02fa34ec44e8a928283005c0a382108217005c1258147042e31d465187190ece1d1438d83268087005c085815905e61124235814703c20a6c05a90730f720d1c03b83df085e0d6c0a08a0b05fe10ec3a2843d0e461e5c376861f0c421e0445f883706ee090416d804311d2004490685a685ff005c0a38a0b0421042e0ac82f304ae10cc00b877d08920c6c3ea86f30496100c0a385c303c21d1438d845f08f6191c8b78ffb02ba20c4267853505fe1e443c987310216187c025853304e2090c44981091da109c600b827088f7005c22f877d0cea1c64841824304e1117e00b8ca088670fe435e82f287f3005c6b543af8e4a1b741d74265887a11ec132860705210cf619e870b0132008443b42f385e6005c2194387802e3062179c257002e0bcc60d82131a510bce10a8cb9002e084c2f28c0e82b30bcc7df82f31ff205641c383f908b7084c5ef43f985e63fe40ac8cd4870f0bcc7fc815914f1082e00b820a85e7005c2f282f3028e3582179c0170bca05641c3844f05e60e7410981fb181d0e7600b816b15490bce00b82f2870f005c6698307802e0c1c53b433f802e3392105c5e51549019e264806682b30e1c24f8c91073a082c31e9261230e059c22d81590cae2f3c23a8355067e1df41b5845f0a4a0fe222fc45f0d5e18c4601449f88b612562f28c1088b70564109839c82b329041c38657073a082c22b918708ea1f84230877d02b2227c2f7860488af179455344338efa1eb4137c17d155d013e64881fb02ce0d943a7818f03a2013c137442b820e3afa214c62d0e82220c45d884b0b5214643e3439d870e3efc65783871f7e2fc41c38fbf073a030c1c3863d04161df41b58657056e059c8c38c9124c21f841aa83f90e3249547ca8c870e1634321fcd27d0c0a14ec06f85bd1f221be42728f92873b0e1c7df8a8a870f095c00b820b0efa05f43d68147116d0ad600b8cfc84e317946344257802e2aba115c39d14a9082e1158c1d04ae084c105425784562aca11cc017198908ae115836b024f1e94093422b802e082c114cc19002e084c557420b841608a400b80b508923efc2ca8d6a8453005c10582291a52195c2a185ef1a1108a610580170d0e349a108c5e51ac5049e8b18cb9024e332435d864903c2195c54e82c1069e1d5411c872f0d26202a105c36b042208a410b820b002e051c06f8fbf1a9a306c2c387450e3615ac4808fa8842f282c10b42299a562c5c10ac0171a4d0846108821506d6085c10580170e32051c7df87671a9a306c6638ca30e361d1406180991ed649547d842178f4e1e3a10ac2110fc20d5410a821717e62a346908cb10e32343c6448c91018610d492a8f94842f005c65c82171a39085610883550fc20dac2cc82150e32343c644843511c61c6c8684215842a085e3d2878e842b005c68a4211802e345c5058fbf1ab1082e00b8fbf156102061a387d4802f005c214865b0b360204291820a802f085404080170422085c1148ad084230854040801708522f541088b06842b005c214822b14e208545ea422b842e08ac51840c79486031c5e8422392020fe20fcc33d1785069e20f9330802f005c21481f90102069a0fcc4290fce005e00b82b50852201422b86492256059c24f842904e102c6553833d1935005e2ff8429002e10cc1c380b50416201200bc4290cb6005c12b842b0416116c10b82230a3a07e439e8fed07e6051405883391599095e214825688b7005c2148b1888770a6c1a385ec885317fc21d84290866493c509443b870e10ce040859a8857005c32d9251002e231a214cd430415031e06380c31815042e085840c87f31c3c53742fd85fa0efe1f1879a872f10e41cb40a1814214721ccc5e516650e5e3a0870b0ef10b8e23388d08573062c93c42b59fe2082a12bcb1b042e2b8a111cacf042e2bea105c08105c5034e0e981d700da076a040c0d30416005c040822300722f7c44880170102088c01c839700e60ad4223829b06923fa41df907307be0ae406984dd014e2f9c1ae8c1d0bd6095c60a814511420742111cbf10446034a040c399010105562dd8406810305542f5808117bd05561cc8017072e05541a6844708da122c1ef8fe90572034c039862907f22f3a15ac34d01660ad21fccc1d176a2f9c8a5873d04aa0d7423188b9145a20f40a28af9075d0fc620381d8879f1e442ec4397872e0e6610580d2872f17f45fd42ab8f2217520aac0d303ce082c1cb40d3802e196c155834d088e034c1cc801705560ae425c80d3088e0d345cf877708da455c5b986c506ba1cf47f688b9117e230441b8875169a35540ef84650482016c14b82d905b602440598709172205545ca439981da350c05780eb025a160c46d85370a421a4416e40d3802e034c155c0170556461c47d82ab002e461c10b889085570aac5c142d188020b421c3c71f0e4d09ee21d827a86fb11141cc43698c5a2caa110c22123f90d8621985e88573111c2af408186d602020a0c14106d1096e3218716821710a41e740b188661b42014c4d1189d005e00b802904162f0a014c0170162096c0a38b64802f042c105802904b602c40a3801716e63fb445f88370572051c1fc8b60848f) (ReplayFast.packedGroup 6 0x1e240e84149802e2e7207bcb1708b103a603986f681a303445cd82091829034606880e9002e2022074c0d104121794608863724c216042f78bfa81a3005c5ce80b1816217945cb40b186de16042f78b8a815b18e42a440878b024982040cc1104122e5a027c017162e10fa021c04f001621140218c910d16237a021c00b108a010c04086550a82003c0f380870c0a02c447180ad14e902c607380b101a2084c5f38c11183a2f7c1f588f081a32acc5208a6314f212e423083f304c9021e021800b108a18f4043804f809e0204021800b108a195431e86692502003c27c854309ea06ec12587190e361b1c2a084071146219406c879105460c62056c213010b03a45ed873b17c1013e021800b108a19540688605010a013c05680f7042605062fc8c1081ef010c00588450caa0344302804f0016211405680e681a3002c4228043009e07d2042c00b108a010c02780810caa02b438d800f14ea021430285f9154d021625a8719113e44043778f12809f010c027800f0016211432a854324aa4a6c0a2863d05ce10c404081bb0e361c640f081fd0322064c0e4919311a6174c0a783cd113e0524042821301a203a639e8912810b084c06881f906f22f9a027c00b108a021407b81950322075c027840681cf17e468f40b18bf202c2027c00b108a021407b804f03290216005884503fa064c203800b108a07f40c981910086195431e9281010206ec00786690e320764450808506ea106c20f83590b4e1f840ab814101d2039c1f983cc810b1c6c0f081f3237e02140be873708e61f841aa8841042205643b98769050a129c7714211a1761db486a41fd801621140eb85db0ec6101a0fac63d010d052669585150f0e223206cc0d9029106ee0b3858f04b617520d3ceed01de3e5a0abc71b0e3229d444f90d082930524873876d2239036639c876902921dcc87440878b0a4a02040c1270087003c00588450086021c0ab81a701020e840dd84e909ee1fac06c4081802e07ac38d8745010242320d3c043010e1eb40abc00b108a35040e3874b0a35021e05d87ad001621146a0815d1972010c3a591630c92003c043867b02ae072428d4157801621140eb875d1611021e32c81e1069e1d5418c872f02ae021c3a78510815b059c1d081bb15d6074469880ad1141010e02180ba832b191c3a78019034e07f206cc1671922237c45181d303221d3a021c0430f5902d60c983d88103020405a82d304260f2c1834043802e350402181cd197203640ca81f51a0a2a4c1098bf883eb1624273417d8f2a1d8c3ed40d99a8232e48b18043039a140c37e85008087003c126804306b208540be80d92052084c040417d802e29dc1158a6081b3005c12c40bb802e09ba05ac017190a18cc6694081802e1bfa021c0170efe334c1fb8c4c801f010c005884508a6003c14d846b01021ee448180770156228421d8659079d003e05a800b108a036431e92810176003c2c2415982b231b439e8c3a82b31cec39f8c3e80af442c26690fc801f002c42281910022003c0ab807110ca037c02b40f782ba06340e840d9802e056402180b5001621140a3881b08da1d8c0fa871b0e8a036407b848904dd03de22981e11146219400787c881b3002c42287630cb2010c23686a9103602d422981e10d620f7c0be87c901b2161c12b82111f2e03dc8644211821a03d47d4417d802e06440be807103a209a40a28c5f188630f463a8631145907d600b881b0e361d140fa420b820e03d475f4159801621140ab815902ba006406f841083eb005c25a858b036a1bdc88990fd0276132c885417d80e2236a0acc453225607dc46b80cc80af4ca402b4043808618f400588450176004400780b52502013c2c2840710c9050638d88e311e610ac7cb404f8ec6055a021c0170452085201cc01702f9002e00b80431ff2013c0a38159089e2e1466c8405007220e438c876702ca170c2ab82d50015013e02780431ff205040d2c0170ebd05062f2839c809f3364021c0431f7e0504027845b009e29e20a0c04f19a9002e005875b0a2903465f08bbb17b208dc5eb40c587760f4c622406b867640da027c04f1f7e010a027c04f0086049c32b806b230e034406283f30e7a050410981f90a2a11741328bc28283290439e8515116620fc2f788bb0c0a227c8ee40c581a2010c32b804f17e22a2c28a835d07ce22cc1d9883f018a17bc45d860510b618c468540d18086049c0688c1d04262aca068c043024e013c6788a8d17e60f9c1ae848d076501ae0218127009e07d415b815903ce0fcc39e85e508ae01ac05884b919361174132404f808605640a081a501a208448c3901906b2013c1f9820b067a084c601421181a2050410984948417084c5e1406b8e7a0fcc31e81e108a602d4035912b06b605142f288010c62084c5fe40d1834a05040218159056e461c80c8c8706b2313c027833b0486152c686404f83f6107c648836508de013c3c880d0834b06940a08043024e084c60e41f58bca35920d2c043024e34aa0a0ca4102822a2c0d28a6308c20fcc39e8a570d9e0be4121824910ae2a9c4118835109a32420d2c043024e2aca0a0c0430cae0564237863d0b860784229829b01761fec05a918700d644ac1b3800f0022097c2cb81f50a221bb4340915d2376103418082510782012c1e9810b8bca2942021c01719ca))))) (q (q (q (ReplayFast.packedGroup 6 0x27e04f8c02848303440f3822e813f08fc104821301e6027c1178d48813f08fc23a86ab04b618f432a8669067a08fc04f8cf507c211d4355825b042603cc1628c9508c2077c39e829105f2318204fc25b047e084c07984750d560b1423086231a8e3184316809f0d5d08fe12d8d0d047e096c6868c03040e3f34079423f9f7e2e42118cd230bc6347a0a0c14117f508be2f8822f01622b82117c22f070e08bc1188637047e32e407187df02d632446048c1d24c2300c5e18127012215941c1423f845e2d32118c2310be20e62118c49503420824058422f8be202c606e80b101ba18f493085810d2908667fc807d06e5037632881df02920b4c1bb83f90eee10dc0f5913d170a0374310825b04b2156c283825e83d70ddc23a87ad024e065c0d5c5e504b1065e1bb83f9086e11840ef80e30fbe059c648825b06aa1c6422f8fe5012221dc20a88c1082e0db41f7416d8cae2f92087c37707f103ce5208257035605b40cb8a1304ae06ac07981df03d62ab43288219021e2acc11786390c6e2a6c55381510b1a197c2148a63107e111c3dc831b14ae29b454092c705c5043e08781aa845f08647cd8256843306ac3d4825683d7095c0d586550a7e095c0d587a901e6095c31b81ab032e284c3478ab3154e18e454d865f14c6111c0a8831b14ae103c54041ab832e284c079836b0086481a0cbc257041e2a2c102816d9f7e28a2087c01f04ad03ce09380f3021e2a2a079c257024e11d407992071ff2284a087c257104a284c32b87a90bf6193455340f3841e290200ac10f0029036e2138567243902ee4468c9c816b08e41a380f302da07bc22f80db238e02ec1a5834706560b4c1ac812707f2152c12d8197056a08841a5800b0c8e21147fd815d099e02d20cbc3f907c608840a3864704b23fec0a6c14506d1036e8e3834b068e0b4c06d8355170a088206dc0db017600e424391c705a605341a58347044205ac5c28c8f0cc2059433b881906c6479433e921d0ce206ba0b6c07f01e5054e0f1823f061209f2079c0f304710536168838a81770d2c05d412f8c6a1de206dc34b01b602ee24480ba81b70d1c06d824a81e70d2c12b40db8696095c06d834b068e0cac07982210482117c04883f902d6152c0978b8524a104be2208355064e0aec3168f1481e7036c1a5834708d60cac11081e1191e20348b78373070a083414b82cd049a22b417f40db88d611147bd4093869a323c20281651072046c3de888903d606a203fc7a70071014e1c88c0280972d943f48b908007227c09782568003078c10e8197084211ac245819700021c240d5842d0842012c48d887105b601d4249807f00a2014c001838d03c2477c10c400380021c24216842105b6078c0f0861b05ca1b540ce825102da03cc2df869d0006053430440039bae378c6bb8e370005012e0f280db0356065c0008709085a078423580530096205419083ad045e04bc04980010e121874308889f02a6153c4cb893914ad08be0f09202832f0c4411781ab06960c2c1a38311032e14c40f741978ee2065a117c4890f4106ae13b83af080a08bc118834b06161bdc0f791650276012c0d54231875e100c216846b04620c84178805321a508c621080010e1208bc1d78403080a09dc216823102761bdc0da83451c8a067483282db1c360ac4142422f88421b8c20441ab845e06740d543af884211ac24583110a6210847b783af04ee16221d7d1650096014c30b861108d60ebc1a381970cce07ba1d7c421091509de210846b075e122c0f1821d080a0ebc000870903c607941bd842d0842078400c805301e609dc16d926d012629144d685b91b3d09de20281e303ca0dec46d40f381e61b2c49c8d891afa09dc6bf43af83c607940f0834b003201441d78489030a08820cbc4b103d6065a1d7c1e303ca0dec0eb43978c5a0e5a07ec00b02ca03f4422439d870e05241bcc20904290cfe48e81ce866703047f74233889a08ca0a1c1cb0285092621b8b1c824f2f7c0938b73041233541038a79067e092444d4017802e0cca02ec01700b90dde00b843e86e7005c2964083802e020a0dac01703690d9e00b853c86b3005c3d84355802e1d9a1a7c01722f50cf600b9176865f005c3014327802e351218cc01716610c1e00b8d6685ff005c60042f3802e2f72169c01716710b3600b8bc0856f005c6374285802e30aa138c01716e109be00b8c6884cb005c2b7425f802e355a12dc0171a95096600b8d60849b005c60d4237802e34fa093c01719ca18f40938ce30caa08dc3344127802e096c5858ce50016093432b81270c9a096212dc01719ca083c7df8cd4849b005c672823717bd092600b87a919c908de3d4801719ca09241268127002e093411b8ce5049218f40bc8ce90cae096464880e30ea6024466d8497079a159431888c11916337212cc01719d2339431e8179190233842a988b9118221d412c85e519c5096600b8ce90c5a1ddc0ef8ce525022f942b28cdd19b60f343298526849b33541078b0a849333541048b72846f33541098a78845308a4115c21b040a2fc2114cb83042f083c5a642118c7a44f4021420b8ec20ed20fec6550a8507e60fc8b5101322d620fcc095012e309a0fac41b0f6d07ce00b87b4834f082c0d341ef802e31ca0ddc32b06e60ac41598f2c832b06043ff883d075d05f619781ee82af) (ReplayFast.packedGroup 6 0x50e0f7845f06b20cb4342412b80da050a091cba502a22cf207cc73f173100fe1a580d308d621ec01f83a51f7e1ea43b188430812195c2558491083e19ac1e283c70e320dcc18f80f9176a064c102901102f62d7a07cc8430f52048c08b924c81431cf41ee4015814201cc00a812a81a7034c235834b22fe12ac0c340d3807e1d8c1a5879101a60f142018485064606ec06b81491a8603e42ba837281a70d2c235803f0f22151c10b810f074a1ac42459073083e0c841e880d3030f0b4c0c3814881a70d64093814904f6034c12c4217874a049c10b834b08d60f7c245841f0466124401f83f70ec61e4415b8547064217941e8826f06ca076c19f4217874a0d9a01fc8af06ee00fc1fc4123881611dc10b84ff04d60c3a01fc123007e100c0ddc2d3030f08141c34123915e00fc3be83df074a052409381711a86092c39e843d06b2117c1aa8719013e4774841863111821c6c3bc88270fae105c51b403f869611bc3588491007e1ea40a4403f86963dbc2258491007e1ea41fc403f82460d2c01f8f6f083e16cc060846f083a0f5c0bb8431092241cc1d287a9070e1cf48a588b9117e1ffc41b81870826052a0c3c2030c9646ea0a5c1ef06b21782091c3a5024d00fe1a5803f092102a60dd85ce807f0d2c23786b1074a3dbc20e844707aa0f5c18e824b030e02a43d481230eae07bc01f82d3046a090c1fa8fbd0296052211ac2f3040a09c2091c37104fa247409141878f52061a0c9c09f185a1c2c63b418783de0d2c1d2846f1ede10741ea831d088e112c1aa871907ae061c40f814e830f092c1aa828b0326061c2c180730469064e85c90e5050641120c3c193030e09fc85e4193832608d61fd8372846711bc51c422b800a0d4210dc72b0cd10266453813d1411025e04b809916c9085e24e909683db113416e839f05b106ce0029158814301cc2c0812c80af015c27684eb09a63c0a02bc4d909e2136c882400580ae01742268005069a02841b980f1842a039e1078386819b0d0c8fd40ad8afe02b202bc2c5000a0d340b68056816718340d9405786e6015c1158b8280af0dcc10d8216800b02cc1628349069a00145b58bcf041232ba002c005069a033402b82bd01660b141a680cd00ae00140aa817880af113405980e70b0219b400280570caa4a04006860d0c2206d40c880f1105e08cc0ec8235085e07b482e84fc846b1e542ea4233839217543ca82cf0a0608cc97941b5a5020506306802c819b039c0598581058a0d340a08407036a03440c98763019906d61a6800501ce02cc1628141080e0f7c09385810656347c5c18bf108ce06d48a586ad0bca498445c841706b6348c3058763105208d20a0c0b3058a001402b826081cf00141a6814101ce341a0a0c0b3058a001404081410bf22e2a0a0c209028109860ec81d703ff04e40b94155810208242f28c1481670d3402e80eb07390016002816900ba059c1a680b301a2348c32b807b0bde341a059c005016605a41a68154816700140b4805d0c6e059c0b0805706920cac0eb80b301a24a0c2c7877b114206440c9857f0b020a7413086f70b6e0f4c0ff8c5b026e1bdc1dd41ff8a2e0b8422a809f024e31dc49085f6816700140b48349069a02ca0dacb171a5502ce02e863724c2160408c86f71a0e049c6278caf1a2e2fc48f983f701963e62002c0050c6e190c1484005800a021c0ff8290800b0014059413f885a0a7a002c6410c6e0012059c04f027e001602e836b0b32015c1a4834d03b2074420086f70f5a06d44208f111fbe00141c783db03dd00161538513016600147b4413f8cae2f943c580570ea61bdc08f8be50c32186c09f844d057504fe02b81d1027e1d4c08f81190c3223fc00c818f03b20d3420342bb83b20e3c15d82e1105616bc11842bba46a08c61dd813a80af0aec02b8121153903b6307933e819b033494040578576048493080730242046c08a82bb0cae1d4c076834d0c1e18e425a88ff057e08c402b42cd841205e202bc6f701a21c6c4718d0723e6015a15fc60d1142175a15dc0ed05230d341ce4231852224740068073024203ac1a6839d0276195c3a98803041208c2148c91d001a03ac1a68178850b0a74053808f0a1e1c4a0b1c443013e18c43bb835508be293414c809b1186058c15f425b821e1ddc1bb809f191e0594075809106aa117c14c887708820afa0c1c06d023a045c46c891c82f32e0c1178b9a80bf081412d8179050a060c10680f3041e081402f8b831022348a0bcc28503060834079820f040a0a440bc889b029105e61028285041e060c14881791f7e0c1a0bcc16b040a0a1410781830522083407984450fc605e431e823e82f3027c8bc8179012231941bb810f03de08e412c835508be18c414c832d0ae50a465c182151a4618f463242858306083c102809f050a2e0c10a8d2302d6113c1ba8d1f01221e94107820d01e608541028b83058a321c31e8d2b086a21dc4608875052215942c082f50a550a469408214850b08143d4825a84ef19fc189425b8292095e0b5823f8bf609620c1c20d01e6083c10281830bce08fa0c1c16b02922e0c02f8182847f096468f8fbf172d027e11f809f06e6093411280f2849b096c126858104ad093612d824d06de351a12bc09f06e61804699424d813e17ec1b9409f84b6027c0938ff90d56096c04f8825024d)) (q (ReplayFast.packedGroup 6 0x1fa010c017012603ca00bc03f056a00cc093835d00ba043c01081490886077400b80450eee01bc1c3847308ca0c8414b805b060501be11c8033024e043c0108149229622e441e816f0066049c00b803f056a07bc1df87590eb617441834033808610141ce8021821e0ddc02183df0066049c20280eb02d601f464781ef042a117c12c83550122032419c80208067005c022810f0eee0ddc01f82b506d60d7421e805d006609640a387df03f6038c6488215070e117c20d841f06aa024422e81df064205f411c403380860f7c03780af006501be037823900860f7c0578215007e0ad4231810f0c5a0dfc22f406f83ce005c1bb81a10c9e0e1c01982150f5a03743e583068067043c3a0862d087a00fc15a835d06d60ddc02183df1a860d641aa8778802f043c02183df007e0ad400b806f024e0d740558215006605246a1814702e2027c12c845f06b20e5a019c04301560854087806f024e1cf421e803f056a0d7402e801700660e1c12f865308ca077c2398659008a1ddc1ef80b10fc61ee420f845f06b2052c18f812f0e1a20cc06082ad0ffe18bc101825902ee2822058c10f00de049c21e803f056a0d7402e801700660e1c12f865308ca077c2398659008a1ddc02183df0f221ab48a5825911724a9c3ff805b02ee080c14b86d8815711d41ce837708ea1eb40378127002e0e1c087804307be00fc15a864f032e117c12c878d06d21a9c126406f8066010c20280c28067010c1838033080a02c2019c307002e011402183df007e0ad40938241042a01bc0198333070d01be01f82b5024e043c39e843d06ba052c419883d01f9005e11c871d008600fc15a806f0eb21e440558127080a07bc00b82550456098a055c36b00ba010c01f82b503de101c17e91c508bd01be037803f056a08e402183770f5a07bc12a810f080a049c39e8489008a1e5c3cc834302661d441809095215a0a0c128902280df08e402183df007e0ad41c3806f0cb2097c18380cb01563fbc10a80b5880a049a037c79f08da08e4022803f056a07bc00b82550456425a022c04506ee010c01f932915ae01bc18386590aa21a5a037c06f01630854055838680df00fc022838704a60ad44678307030201ba022c03f0086011415a838708ca094c1bb83df01621d640698405024e0d741d8883f106a22ec05a40d3808a00fc021840701871d0c1ce40b5821e00fc15a812706ba10f439e914b0296193c0a440b18cb2082c82084730f3e46ec2ef87ad090a0c542028902808b0e1c1298307008a01be087804307be00fc15a875b015601bc10a883f080a22ec093914b10a605240a38258808b00fc15a8181070d010e05880b50472034c0618305008603cc0228215070e11cc02e8209029207840b2844f191e073c052805505ed034e02280b1008603cc02e811b191e0e72061c0450162010c07981ef073a001402e837700fa323c1aa871911120ff40d440b5807e0ad4022821508ba010c07980b100ba0e1c0ef80b50292113c03e825a816b01141bc40ab841208ba022c0b1008603cc02e803f0696011446787bd060e05a40d54045870e077c01f82b5016202d402180f303de095402e83ed08da001422f829908c611141a5810f08821ddc1bb832b1c521f441ad86770292058c15280450cb215dc12c82770e76154c84f88b9235e20a441e909b0ed60bea022c0b1008603cc02e8445000a00fc15a80b503de0954195810f0eee0e1c22f844105320fb43e8835b02a1010e02181a5007202c405a83f901a6027c7f1845f007e0ad40f783ed04aa0b94240877701ca0e1c11081df0186002c0228165191e211416187bd015622843fa81d51f19034e0588043034a02d41fc80e50eee0e1c11081df170a0112021c03901ca1e9c02140b1828602c40728093834a010e0498042816303cc0588143073902c60698127028608540d081e70eca0c1c058838681a7050c10a810f086e1ddc01f82b508ba0d741f0816f029202bc22f80d3117222fc46288370f820d84297823908e60e1c0ef805b052e07140ca87390e820c1c1d08258815f043c01f82b5015e1f7c22981f7029a09620b7c1e70739050e01f82b508da126c35883f90292110c0a180f30366455c093835d22961cf445f88370295050e23686b101ca088207ec8b3070d034e087887710a609340718258812733640f94045824e10f401f82b5028e003c12c816f08bd00fe0698127012603cc9288221001e117c21c8043007e11a435880b50532051c12c873f070e119c06182e50656002c42281df01be06fc1dc854d06b61c746e7804481a7024c0799251007e03f41104093870e043c0498149007e050c23481b308be034c11c8467040a0b4c0bd812700ba122c20e81bf05520c1c04f85e504b2091c2f7823682f7024c0a4820505a6050c01f846903660d7c222852902a30c1c0d581690ac5024e01f814308d206cc06983771a861ac41aa871903de0174049825705a5050e1bb82150f5a0e1c10782090162054202fc20500be350c0a44043808603ca03fc07f01e500fe0bd821508060b4c1ff8471070e4944079803f021e017411c82050292350c8bf834f02861f7c11f417b82f603cc0c3822505a5061e0bd80f308ea1004021c04303e505ee1c3837708ea05ec07382d30f5a1d1c18381eb01a105ee1c38401041e0b4a0a8c747060d) (q (ReplayFast.packedGroup 6 0x74818876b20721dd481480270be21a542f2804106320dcc257863f008a01341e3819b25ea0cda00ec017003a00ec02286df007a3b1c0e590290ee646bc81b401d8076011434a85f106e6170c00e90370ee640a41e38198803b1b7c2bd872d0d6a007454e850b116a4b7c133403ba072172481640279d8e17c434a85e50b8640c43b5876f0eea40e481b9029261e404c270803b00820dcc5798027095e40aa022cfeb0b9640b2020d031205a008c763801f02fd00f68168023819e01640b7902b008a010401185cb1fd621a448584e080470104022816f2056016400b80232062015c270876f0af621a4136903680470104022816f205600f40d084f3000e019c434901304f21b6c814816b00c221cc7dd87cd00460424031406780b2075c0e88061808a05bc81592f9206e005c3b790310d6e13cc9334041808a05bc81581a100823fac2e5801700c240dc03384f30ede40c2033c03d000e19b4084817b242601a2030c16f20560184020804500b24be40eb40618e920106022816f205600f402c81a11c1a3844030856509e640c400b86cd0b0215ec0aa86c101fa3eec01180670f8647c40b581650b8a171c0058b1722e603cc63b8b61013e16ac07d804082ab01840b7902b09e6204c81840618342001c0aa81c92052042403480610ee640da0aac007008a3eec011903b0f2240d408481bc80c3011402c88f902de40ac03087c323e2225c01e81550cde170c00b817b0cd905561d183d102a905fe3ba902882f705ac36992a2808b005c0b7902b207206843b5903109e6001c2e4919f10de221c0bb85990ed240dc35a886d10fe011442280e50976207c28990350aaa05ea022c655008905be02c81a1094213f400b858102de40e42e4919f10de1db44439029108a05dc2ed85a303923eea0b7c1a101d7016425085010dbe20b437890370b4205fc431888702ee1dcc2e185cb20520b541e38fea804f009c35182cb06e61f1428980ea82ab46c480941458af60dca041d0350aaa020a075d17102dd005600a80ea82673f3400b410b8c7a002c2ac8844816b30741048b9e80e3110c2208b648083110c31885070082131c3fe84a103e20514960401f802e00c40c0815500e2101420181cb039a007c2368531115e1ea40a085a5257e0b5445581890e6604cc128837b054210bc241848e803f060403981cd002e00c42cf81cb003e1ea432b81410c9a21142f28b5c803f02d400b803108060f7c0858ba706ba007c3d48657176e19343568bae8217005c018818100e6072c3d48657028219344228207021502d605a8030828305047db41818062005c428801700623f3401880170f520e0400b415583ca078c1bd40a58cae005a018c0a502aa00c45a68213170500c601880f282ab029401880f3043e049a08bc1a916c102c625a80818c6e1e2a02dd05f0cf24142018c0a50062034403981aa806300c42a08406806301b40398181014a005c0e583df162e195c0aa800d123a06d408e81171116175c0188619016247d40d28921013e06a40408b9f044e18ac176403182aa003448e818100e6005c0e6805b0dee195c58b81cb0062175c30c80b30306048408e81170e3205f40d287f71f5604ec164415580e6005c0528155032d05e60d48178832f195c3a98197059a1a5409d8d1a82ab01cc00b86f7162e060405281cd024204740bc81a91f0e05540d5c6951a450556104815507560e3c0f641a9a3ea08242ae405f8c1e017a0d2c21d0931065e34a813b1819060600b816d030106560b68016830302940c080f3030f084c0934181802e15a400b80a501e6072c0c0869510890606445818102762d220c0c21f02762fb20bed0c10cf2430a095c941217d029600b8211039a18f4895841d2536047405280b3025500e6212841b007105ee26492aa82ef1324197417189924d420b7c4c9095105ae26484c480d313240344165899248c20b1c4c9097d05462648264827717e409d414d89a604ea0a5c4eb0275000e38480028133195404c40c3818608f20a4c6590415031e11180c68287137c09d412f86a200141ab41279706081c5f8410f87d2187a07ec50100ae15ec09b40f18caa086a075c711096a0edc3a684b680fb18e400b406f80de01f2073c479219d038e0ec868906e5037609d85d522b60eea069c0730276082440140cb89ce08b2064c13b0dee139a061c63b002d02c630c859311fe0062057c4bd0275006e00d80af1e620ac47ae40af855e0acc83040578a06015c09d40ab894604ea050c6010275025e00f8016812b3a5400b40938f52005a048cfbf002d023658b801680ff2a7400b407d943a025c5b6406f8792138a035c097171a0254649405f8c2a19a202ec65501661c1a02dc4b7114a12d2022c0b30ba9010e0218659078601541c9820b2439010e7be80450a06010c09d40458786072c0cc40439efa13241748056807f040c24487ce807322c40fa40338142049a00ac58100290086046842e802f00cc00b83f9021e01fa00bc021007e0ad41c38033002e0b4c1f2834104b2494410280f30292350c22486432256027c0a287008067085400b80e705a5008600b82d301e2049c01080f3002e0b4c02f83868043494400bc01701e600e40218021080a122409381ef00660fe439e8045001e051c125845f06b21c6c0354045802e0882019c021002e) (ReplayFast.packedGroup 6 0x160494086210c76017402880b504921174454405180ea00c400b8581250218ec02e80050c42195403d81331a561ddc03887831172230446188750f7e027c5c18c870136027c68f8b831a2e2fc42ce81f08063005c58b8075001a0dcc0288030815703e45ba4031802e04cc94180310189021e067894105263c12028c133002e001438c8119024201d432a800d06e604bc37b80c900ba021c6208131022e014433284730156163c25a40c9880e04bc1868305005a183430d80d90ab102ae155840d0652107c21682a1021d00b632a8707005901d60068373000a02ac0648121011a1c6403a80d281b3198c23987a324e221a40e840d38dee04cc0bc80ce80c72c5c03140cf9e1a033c88440c9830202c4062c4b5019102c61b780168157005c1b9858100e613f405580170b0201cc35b80568157005c2c0807324ce13f2051d261002d021e0438efd09823c32043c6ef052643ea02ac4b500a9017600280748043008430f405580aa3c1433c8efc80ab1bbc06790f48027057494d400d86e60034009805d000a1c6403986f7026604bc03681210236045400b80b301da498424c863d0c6e01540bc807f00c6034c025407f809243ea02ec12100fd015625a81db0161014638c81932235004e1b9801703ae00340718139033e01540288005010e057c02e812505aa160425b824f0025021e00b837301c6001410c824b02ce020c37b84b500ae0f4c08f91630e321c6c0c9815900924402041c01700f318f4043405d802e075c0718139033e0154028800502be04942c0805c80eb018c02fc0a300a5017637b80e3000a0174009824b072a036202ec07901c5004e37b813301a20312006c01706e604cc0028655025e003402e85810242047c08c81d7031a004c150805f0349004e0718191002612d437b824b0caa2c5c0a487190e36036c36383d301ba174c041405d826604bc00b9283036e01d400b80ed022a046c24c88a1036900360998373025e005c006805d022a046c090891d01da126202ec00d026604bc00b865503ae038c0c8823b043a0a8402e811f0932017e30c805f0e0e02aa02ec133025e005c07181d7032208ec150800d043a195433680b300ba02ae23982ab0651028e104804a81071c640c9814e80f304dc06c407583ae07fc0714069815e311a033c0a10085019634084b30a21018e099800500c3321c21a809e80b305a43824049898219e4884404787a20362021c373002e18e47db801706e6497c0b680f2806b05f4019c4c10255009e20d92b080232dfc0558b7a801f003c7ce84c11f45003e33c89411f3d001e072810701ea003c00880070066009c00f83a68067001c086810101ea041c0198ea11e3e007c27c8f211e3900ce0728017020e03d4086800f000e0cac0248034800f005c00883a9021a0404083832b01ca037c8b2920d23264334235915710f601dc12580430066007c24881d3033e07f438c8047000e3d3c7b0827f0325011e32a80e509f237ac332861f207a174c38d80d880670cac0ec80330206074475184f31efa1b247528eb10b7a09ac0ac404380220ea407290cd001e0404083914d0dee010c756401181ca005c00780110656037c906846b22ae1a640b94033802e039419581031d5a15ec06f846b10f6455c19580770e32092c09a8ea30506064a008c011001e043408080f5020e005c19580e50066011c024c0170656007c95a40479d4200d675c857b108602fa019c0f5020e039403c80278dee010c75d4011801e005c0088045104a05ca007c0f5020e005c19580e503c2051c224859f0832042c31e8ff90016057400781b70f5600cc32a80270e3611ac245801f03923afc48482e720360c5c41881fd0a763b7c78b80350dee3bfc0328f0e808b1a6400b400b80162112021c55d058e00f61038b60807714ec9204027804e31f419d8c38804f0cc419a8c2c8047061c093821f169900760138ec7003a033c816401d804e3b1c0e08017205a00f481c8769206e00ec818801d004e3b1c01183730af6001c40f90350aaa07f459440418af6005a01ec03b2062242c81680271d8e03ac815403b8dd2009c763902d00ae008c0a28016804f00ec01e8043004e010427b90310ede1dac81b92f92071010e01d81c3205100ee013804109ee40c40bf80451fd6009c020902d09ee40c401d8007003e010c1b990130a260124041903b0ed61e4481c4045804e010481684f720621b3400e803b000e011c3b7886f206e221c36081770ed6166481c8017153a45ca020d02b003a00ec0038027205a13ec0208045206a15540b1886b22e2016481b8769094a15c481c4059a05a009c01d84fb008200740038045206a15540b1886d10fe40ac02c9029003e00ec003802702a205c428f88bd00ea3caa02cc76d105a40e2026c1fd002d01168168027007613ec020902b003a001c3ee9033008a40dc3b98769094a40a481c885d253247c4809804902d5011601d8027103e13ea020c6d70da61b6c81c903520264a648148773103e40da01dc02709f240c40bf8027003e005c2bd858106e601047dd80a300750106013801f002e15ec0dc8372807b06e47dd403b835a3faa013d02d029a001c4a08105206100762e186950be20074818903b004e1dac3b78775207240dc814803b003e4c3c809879106e6144c2bd8007205a0124041403b8b86)))) (q (q (ReplayFast.packedGroup 6 0x12614d834708d6135c3ee8244800b001416b8076800b111c06f8005001204a435980490116022416f805101361bc2028c4ef0159011e0238195001202c425a404f8012028a023c6f70012011c06540138192002602e805100aa002400940478022019a009c013008500e689b8818801f035400780df006b0354088801f001e049c09580170122183c450841f088e1432012c4f9022d007601280930039009606a800f004a032200ec0d5001e0072019c07d024d00c644f8207009500ae04881248053024c2484025823201f42c2401d824a006200dcf550eea3da200ac06b0e7e01ba006c90f023100260468015002201fc388800901c6075c25b9337246a19fc043800d032623ac02380da801b00440eb80e30272001416e800d0ef615e40d980d101b600a2004c01100fe015c00d801d017a00940318005096a034c388870905ba002405386c100ca00ac04f85ad0b6204fc21080fe8057001438482dd039215e40d88406804b024c00ec01100fe12d4052810e8037004403f8711000a1c6404381930986004402b80c5024e004438c8087002a017c0304015802201fc07c84b502ce051c31183f080230294007c11500e6003c0a689410cf2004406c84b50dee43e2008c00f0142007c00880151102001403989410dee039c00d401580e6045400884b5001e028400a84790126006e05480af0276312468d83ed0a8233b200ac0050049004608e8073001e028408a8c91021e004400e8093002a034400d869507ee334200ac01f00e6001400a80258dee00d200ec07308f2024c0d5401b812601a462540118fe6163c0e38080801f028408a807300da0014059811d005603a400e8479001e026c04e80310022043c0498c4e802301b403980a1000a02cc08e802b01d2045400e800f0136027401884790022009400d4031851a09cc02d90a70d7e2372012c04f023a01cc407801f00da001444081b3088e009401c8423050a0e6a00dc07302763122008c08d0e31003e0508115016603a400e8479023a01cc407801f000a00cc007803100b20044047801b00b601c44408c22811f092c127867f0d021b0c0618193051a43cc7ad910b0566168405d401188f2007c039800501da1fc45f88201011e40240e38010811f0a346274011a1e63d6c7ec81e90021016608a811d01d2007423c803300e60014087805905ba033c070808f111e16440c140cf81a601cc0b48849066e18640c1405980e2092c02c824e80e300c400d805b1846033c0c9405b84fe0a3402d403380e6001438882dd003630b413f929e803b047400f8073000a00d4861809d0e2212dc01982dd003a1b0400a828704ba431a00bc071002d00b601680168217042c00b40818102005a095c141002d049e7db8016802b005400b41258422005a090c185002d03c607880168133026400b411f836e005a08dc68f002d04662ac8016822f493400b411597ca005a056c0ad002d044e41080168223150c00b410f8c9a005a086c8af002d04264538016820f14e400b410390fa005a080c1a3002d03f6309801681f33fe400b40f7904a005a07ac409002d03b6162801681d74a0c00b40dda492005a06cc753002d035e298801681ab195400b40d38c6e005a067c7ab002d03263368016818b199400b40bd8cc6005a05ac63d002d02ce00b8be500e61d4c059814309821bdc88240b3896a43c40a586f721e502a609d8d108143005c5f2801f00e60284054875321c212d40a190da8153001485a811d0166436c04e81130e22438c81f80a905ba0e22059c4c10dee438a050c01717ca007c0398005029a250433c80a1101e047405986f721bd02ce00b8941096a02740898711192202a47cc82dd16ca1b9c0e3888b200208042e58bbe8143005c00f80730ea612d486e409f83a6007c0e8409b809e1732019c0170afe001401987110526006c08e8ee4811f005c31b85b681071a943d7407f8a0208c203dc5cd260101e653a80850e76239a03ac075003a3c6c44c828905d63d2203ac28f04ea0a047948f1905d63cd2038c7a90fc90086010810e80bb15fc00b40558b02005a024c005025900c6024807f128243d200cc02301e5003620d85c0800b003404180048027005c2c080a0800b00140998228801b0284002c01702da005c1b9800d0062004c00c80050b02048402a80d100ba018e1189235010d0176031801680ab08c42dd84b4800b001400c811b00ad0016099812f002e03b40098133000a0174092801f01ee015202ec019022a015a02ac46f024a12640a9891c8033004c0288019000a046c0888133025e11bc37b84fd0dee1adc48692e905de02f200cc13300a204bc37b8073024a035406b84fd0d6e00641b284ba80a3142400b4013802e18f400980170a124982009c013002e188c03c84b50461004e00b8115023604840368375002603b400c841f011d00c60068373006201b4090811b022a005c00280b301da014448e823b05710146200835f011e1264212841f0ac6071c14a403186e6003420080170432075c0719137031e00c402891cb0476001402b8b090dc20a8c061805d11da0152028c051002d00c62008017226e00c4028c581096a1bdc11840318802005c0eb818f01c608ec0c581330cda04bc237821d054213548d6400d801a005c01882190266101a018c32b001a0f7c00b80750062) (q (ReplayFast.packedGroup 4 0x3df40ab921c805f2284006402d8f7600b401380f4805b00dc1348079018d0086048800f004a075c0ec818d01ee05ca00ec0571ed5000e001804b040e014a007c021003e00a4010801d01ae00d4188800e803b0074010c02100c6045a010c03300ba10141ef811b01aa0394016802f0042032406c8055007e1c6c05c90cd034d008608d805d080a01fc2018007005a00bc0108eed0e3649a4084402182360174202807f0806001c016802f00661144072809101f6008438d81a700763d32010c0d501a6163c04a8099090a11fc010402f8e7200cc016845100ba100c202807f023600bc242847f007a0184042403d81aa040c0b085b103921fe4484402f81ca042c04a802e805b0174202811b0912024404a802d005f0214103805e805b046c02e84050912025438d80c90122039403f802d1e1e03ec0778f6700763eb2016c05d0122101403f819d09120464306802d0236025438d80b7005e072402c803d02463042031c00901e50186103809100bf02ac39e83bc80bb075c0ec8139008a024c0488174803303dc069804f01f2006202dc5fb182101663b78fe680af07e44a94055823e002a01cc6c9235e101401c40518f72012606680d6800b4c042e682c102010006000811301bd00060028447026611ac000834705360c9402487dd0da9) (ReplayFast.packedGroup 3 0x14201805c8007000c03f4005821a0b5406e8126800704340038005022e002437b80410092100c0eb83d10d7a0004005907306fa00e403d86cb000602fc444809300ae03f40ac8f6a800f00044554005822e1b7c93d4001801e1bdc007811b0002034c00c80eb0b1e13cc04186fb0e5a041a000c133001e0084202809100021224241847d024200340788051005e04f40ad83528003003c0128021080a100c019804d000a1eec08d80d5000e056400080d708da03d4180802706850006000924103260072003c00f004a0084202840300661b2c3dd804d023600b413480c10002490453a801500ea001c75340338dc2))) (q (ReplayFast.packedGroup 2 0xaa003c0f30007004c0498003008608a405a804e800b00040214003801202c402380110012028c03e88ee8003045c00380050002000c008800b003e024c06b8097024e03dc00b92a5020a01f42238011017e1c64125800d035e07e400d400d8062014a003c003002203ca002c003003e00a2001c0010006) (q (ReplayFast.packedGroup 1 0x1e02d8001801e00340218001000d000e0018042801f0244001800e800f008c003400fa4be001a006c20d000d002e11280068013087c00340038006) (ReplayFast.packedGroup 0 0x40028bf1000e000c0008009169900160028007800e0114000800b17e1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36819 : (runProg 6 (evenMask 217) (s36819,get4 s36819 0) p36819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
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
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h60 h64 h66 h79 h80 h84 h99 h103 h108 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7347,(R u1 Z3 1)⟩,⟨(R u16 Z729 16),(R Z4735 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1442,(R Z5280 u79 79),Z1442,Z1442⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6278,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z218,Z3696,Z7557,Z218⟩,⟨Z1001,(R (R Z4845 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1641,(R (R Z5439 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u113 Z2507 113),Z6610,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4052,Z7760,(R u16 Z367 16)⟩,⟨Z1172,(R (R Z4962 u56 56) u120 120),Z1172,Z1172⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5709 u103 103),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2719 113),(R Z6848 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,(R Z4280 u84 84),Z531,Z531⟩,⟨Z1336,Z5143,Z1336,Z1336⟩,⟨Z2074,Z5986,Z2074,Z2074⟩,⟨(R Z3181 u64 64),Z7090,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z7497,(R u1 Z36 1)⟩,⟨(R u16 Z792 16),Z4758,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1487 93),(R Z5314 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6390,Z2329,Z2329⟩⟩,⟨⟨Z270,Z3800,Z7586,Z270⟩,⟨(R u93 Z1082 93),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,(R (R Z5499 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6713,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z398,Z4114,Z7844,Z398⟩,⟨Z1196,(R (R Z5017 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1939,Z5736,Z1939,Z1939⟩,⟨(R Z2810 u56 56),Z6895,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z565,(R Z4338 u103 103),Z565,Z565⟩,⟨Z1359,(R (R Z5193 u79 79) u84 84),Z1359,Z1359⟩,⟨(R u44 Z2150 44),Z6058,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7137 u99 99),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7514,(R u1 Z100 1)⟩,⟨Z883,(R (R (R Z4780 u56 56) u79 79) u120 120),Z883,Z883⟩,⟨(R u29 Z1509 29),(R Z5357 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R Z6458 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z300,Z3877,Z7646,Z300⟩,⟨Z1121,(R Z4913 u103 103),Z1121,Z1121⟩,⟨Z1787,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2556 113),(R Z6747 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1222,(R Z5059 u79 79),Z1222,Z1222⟩,⟨Z1967,(R (R Z5784 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2965,Z6963,Z2965,Z2965⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4446,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1393,(R Z5217 u79 79),Z1393,Z1393⟩,⟨(R Z2188 u108 108),Z6130,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3339,(R Z7206 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z162,Z3635,(R Z7534 u99 99),Z162⟩,⟨(R Z983 u84 84),Z4808,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1556 29),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6534 u99 99),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3996,(R Z7697 u99 99),(R (R Z351 u79 79) u103 103)⟩,⟨Z1146,(R (R (R Z4933 u56 56) u79 79) u120 120),Z1146,Z1146⟩,⟨Z1830,(R (R Z5634 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z6817 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z489,(R Z4228 u79 79),Z489,Z489⟩,⟨(R u93 Z1286 93),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,(R (R Z5843 u56 56) u120 120),Z1996,Z1996⟩,⟨(R u127 Z3042 127),Z7011,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4592 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R Z5245 u79 79),Z1414,Z1414⟩,⟨(R u44 Z2243 44),Z6202,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3384,Z7284,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R Z7364 u99 99),(R u1 Z7 1)⟩,⟨(R u16 Z780 16),Z4741,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1462 u124 124),(R (R (R (R Z5288 u56 56) u79 79) u103 103) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7563 u64 64),(R u65 Z232 65)⟩,⟨Z1005,Z4854,Z1005,Z1005⟩,⟨Z1650,Z5462,Z1650,Z1650⟩,⟨(R u113 Z2511 113),Z6654,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4060 u84 84),(R Z7782 u99 99),(R u16 Z371 16)⟩,⟨Z1179,Z4985,Z1179,Z1179⟩,⟨(R u45 Z1886 45),Z5715,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,Z6857,Z2734,Z2734⟩⟩,⟨⟨Z537,(R Z4290 u84 84),Z537,Z537⟩,⟨Z1345,Z5152,Z1345,Z1345⟩,⟨(R (R Z2081 u103 103) u120 120),Z6006,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3206 u125 125),(R Z7094 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7501,(R u1 Z40 1)⟩,⟨(R u16 Z796 16),(R (R Z4764 u56 56) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6406,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z277,Z3824,Z7607,Z277⟩,⟨Z1096,Z4887,Z1096,Z1096⟩,⟨Z1735,Z5526,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6720,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4128 u84 84),(R Z7848 u64 64),(R Z403 u80 80)⟩,⟨Z1200,(R Z5030 u103 103),Z1200,Z1200⟩,⟨Z1946,Z5745,Z1946,Z1946⟩,⟨Z2893,Z6946,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z570 16),Z4350,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1369,(R (R Z5197 u79 79) u84 84),Z1369,Z1369⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨(R u127 Z3300 127),Z7149,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7519,(R u1 Z104 1)⟩,⟨Z907,(R Z4788 u84 84),Z907,Z907⟩,⟨(R u93 Z1529 93),(R Z5366 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z6478,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z314,Z3902,Z7664,Z314⟩,⟨Z1131,(R (R Z4917 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1818,(R (R Z5582 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2575,Z6795,Z2575,Z2575⟩⟩,⟨⟨Z466,(R (R Z4174 u56 56) u120 120),Z466,Z466⟩,⟨Z1230,(R Z5066 u79 79),Z1230,Z1230⟩,⟨Z1972,(R (R Z5803 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2990,Z6976,Z2990,Z2990⟩⟩,⟨⟨Z594,Z4520,Z594,Z594⟩,⟨Z1400,(R Z5228 u79 79),Z1400,Z1400⟩,⟨(R u44 Z2197 44),Z6150,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3355,Z7212,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z166,Z3642,(R (R Z7538 u64 64) u99 99),Z166⟩,⟨Z988,Z4819,Z988,Z988⟩,⟨(R u93 Z1580 93),(R Z5398 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6554,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z355 16),Z4010,Z7721,(R u16 Z355 16)⟩,⟨Z1151,(R Z4939 u84 84),Z1151,Z1151⟩,⟨Z1834,(R (R Z5648 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2628,Z6823,Z2628,Z2628⟩⟩,⟨⟨Z501,(R (R (R Z4238 u56 56) u79 79) u120 120),Z501,Z501⟩,⟨Z1304,(R Z5107 u103 103),Z1304,Z1304⟩,⟨Z2032,(R (R Z5858 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7026 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4630 u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1418,(R Z5258 u79 79),Z1418,Z1418⟩,⟨(R u44 Z2247 44),Z6222,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3390,Z7307,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7391 u64 64),(R u65 Z25 65)⟩,⟨(R u16 Z784 16),Z4746,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1470 29),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6355,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3741,Z7572,Z247⟩,⟨Z1009,Z4862,Z1009,Z1009⟩,⟨(R Z1657 u80 80),Z5471,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),Z6674,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z382,Z4080,Z7803,Z382⟩,⟨Z1184,(R Z5004 u103 103),Z1184,Z1184⟩,⟨(R Z1920 u103 103),(R Z5725 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z6873 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z547,(R (R (R Z4300 u56 56) u84 84) u120 120),Z547,Z547⟩,⟨Z1349,(R (R Z5161 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z6022,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z3242 127),Z7108,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z7506,(R u1 Z44 1)⟩,⟨(R u16 Z802 16),(R Z4771 u79 79),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1500,(R Z5330 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6426,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z288,Z3856,Z7625,Z288⟩,⟨Z1108,Z4896,Z1108,Z1108⟩,⟨Z1750,Z5540,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6728,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1204,Z5037,Z1204,Z1204⟩,⟨Z1950,Z5756,Z1950,Z1950⟩,⟨(R u113 Z2933 113),(R Z6950 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4388,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1382,(R (R Z5202 u79 79) u84 84),Z1382,Z1382⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨Z3318,Z7164,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,Z7525,(R u65 Z125 65)⟩,⟨(R (R Z933 u66 66) u84 84),(R Z4792 u84 84),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u93 Z1533 93),(R Z5373 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z6494,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z323,(R Z3982 u79 79),Z7679,Z323⟩,⟨Z1135,(R Z4924 u79 79),Z1135,Z1135⟩,⟨Z1822,Z5602,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6803,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z478,(R (R Z4192 u79 79) u84 84),Z478,Z478⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5073 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1976,(R Z5817 u103 103),Z1976,Z1976⟩,⟨(R Z2994 u124 124),Z6986,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4534,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1406,(R Z5233 u79 79),Z1406,Z1406⟩,⟨Z2209,Z6162,Z2209,Z2209⟩,⟨Z3370,Z7242,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z176,Z3649,Z7543,Z176⟩,⟨Z993,Z4827,Z993,Z993⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2490 49),(R Z6570 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z359,(R Z4020 u103 103),(R Z7733 u99 99),Z359⟩,⟨Z1156,(R (R Z4944 u84 84) u103 103),Z1156,Z1156⟩,⟨(R u44 Z1838 44),Z5661,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6831,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z509 u66 66),(R Z4258 u84 84),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1322,Z5122,Z1322,Z1322⟩,⟨Z2052,Z5939,Z2052,Z2052⟩,⟨(R u60 Z3067 60),Z7054,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z696,Z4656,Z696,Z696⟩,⟨Z1424,(R (R (R Z5264 u56 56) u79 79) u120 120),Z1424,Z1424⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6242,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3422,(R Z7311 u99 99),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7492 u99 99),(R u65 Z29 65)⟩,⟨(R u16 Z788 16),Z4753,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6370,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3767,Z7580,Z263⟩,⟨(R u29 Z1044 29),Z4870,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6683,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z389,Z4102,Z7835,Z389⟩,⟨Z1191,(R (R Z5008 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1930,(R Z5730 u103 103),Z1930,Z1930⟩,⟨(R Z2784 u120 120),Z6887,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z561 u79 79),Z4318,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1355,Z5176,Z1355,Z1355⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R u127 Z3246 127),Z7122,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3568,Z7510,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4776 u79 79) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6442,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z295 u66 66),Z3873,Z7638,(R Z295 u66 66)⟩,⟨Z1117,Z4906,Z1117,Z1117⟩,⟨(R Z1762 u66 66),(R (R Z5555 u56 56) u120 120),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u113 Z2552 113),Z6740,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,(R (R Z5047 u56 56) u120 120),Z1212,Z1212⟩,⟨Z1962,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1962,Z1962⟩,⟨Z2946,Z6955,Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4402,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1388,(R Z5208 u79 79),Z1388,Z1388⟩,⟨(R Z2184 u108 108),Z6114,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3323,Z7202,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7529,Z141⟩,⟨Z959,Z4799,Z959,Z959⟩,⟨Z1552,(R Z5377 u84 84),Z1552,Z1552⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6514,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z347 u79 79),(R Z3988 u84 84),(R Z7687 u64 64),(R Z347 u79 79)⟩,⟨Z1142,(R (R Z4929 u79 79) u103 103),Z1142,Z1142⟩,⟨(R u44 Z1826 44),(R (R Z5613 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2590 49),Z6810,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z483,(R Z4212 u79 79),Z483,Z483⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5079 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1986,(R Z5830 u103 103),Z1986,Z1986⟩,⟨Z2999,Z6995,Z2999,Z2999⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4556,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1410,(R (R Z5239 u79 79) u103 103),Z1410,Z1410⟩,⟨(R Z2238 u108 108),Z6186,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3376,(R Z7259 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3688,Z7553,(R (R Z190 u66 66) u84 84)⟩,⟨Z997,(R (R Z4834 u56 56) u120 120),Z997,Z997⟩,⟨(R u16 Z1623 16),Z5420,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),(R Z6590 u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z363,(R (R Z4034 u56 56) u120 120),Z7742,Z363⟩,⟨Z1167,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1167,Z1167⟩,⟨Z1863,(R (R Z5689 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6840,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z513,(R Z4272 u84 84),Z513,Z513⟩,⟨Z1330,Z5138,Z1330,Z1330⟩,⟨(R Z2056 u56 56),Z5966,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7085,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z719 u80 80),Z4702,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1431 60),(R Z5272 u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6258 u99 99),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3455,Z7316,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R Z7353 u99 99),(R u1 Z4 1)⟩,⟨Z750,Z4736,Z750,Z750⟩,⟨Z1445,(R (R (R Z5281 u56 56) u79 79) u120 120),Z1445,Z1445⟩,⟨(R u44 Z2264 44),Z6282,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,Z7558,(R u65 Z221 65)⟩,⟨Z1002,Z4849,Z1002,Z1002⟩,⟨Z1643,(R (R Z5450 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u113 Z2508 113),Z6614,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4054 u79 79),Z7761,(R u16 Z368 16)⟩,⟨Z1173,(R Z4971 u103 103),Z1173,Z1173⟩,⟨(R (R Z1869 u99 99) u108 108),Z5711,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2720 113),(R Z6850 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z533,(R (R Z4282 u84 84) u103 103),Z533,Z533⟩,⟨Z1337,(R (R Z5144 u56 56) u120 120),Z1337,Z1337⟩,⟨(R (R Z2077 u103 103) u120 120),Z5990,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3182 u64 64),Z7091,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,Z7498,(R u1 Z37 1)⟩,⟨(R u16 Z793 16),(R Z4760 u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1489 93),(R Z5316 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6394,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z273,Z3818,(R Z7588 u99 99),Z273⟩,⟨(R u93 Z1088 93),(R Z4881 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1723,Z5501,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6717,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4122 u79 79),(R Z7845 u64 64),(R Z400 u80 80)⟩,⟨Z1197,Z5022,Z1197,Z1197⟩,⟨Z1940,(R (R Z5739 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u127 Z2828 127),Z6896,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4340 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1360,(R (R Z5194 u79 79) u84 84),Z1360,Z1360⟩,⟨(R u44 Z2151 44),Z6062,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7139 u99 99),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,Z7516,(R u1 Z101 1)⟩,⟨Z894,(R Z4782 u79 79),Z894,Z894⟩,⟨(R u29 Z1510 29),(R Z5358 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z6462,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z308,Z3878,(R Z7654 u99 99),Z308⟩,⟨Z1122,Z4914,Z1122,Z1122⟩,⟨Z1788,(R Z5564 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z6753,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨(R Z1224 u56 56),(R Z5062 u79 79),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1968,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1968,Z1968⟩,⟨Z2978,Z6971,Z2978,Z2978⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4450,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1394,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1394,Z1394⟩,⟨Z2189,(R Z6134 u99 99),Z2189,Z2189⟩,⟨Z3351,Z7207,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z163,Z3637,(R Z7535 u99 99),Z163⟩,⟨(R Z984 u84 84),(R (R Z4809 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z6538,Z2469,Z2469⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3998,(R Z7699 u99 99),(R (R Z352 u79 79) u103 103)⟩,⟨Z1147,(R Z4935 u79 79),Z1147,Z1147⟩,⟨Z1831,(R (R Z5639 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z6818,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,(R Z4232 u79 79),Z492,Z492⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,Z5845,Z2001,Z2001⟩,⟨(R u127 Z3044 127),Z7012,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4605 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1415,(R Z5251 u79 79),Z1415,Z1415⟩,⟨(R u44 Z2244 44),Z6210,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3385,Z7285,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7371,(R u1 Z12 1)⟩,⟨(R u16 Z781 16),(R Z4743 u103 103),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5290 u79 79) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6351,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7564,(R u65 Z233 65)⟩,⟨Z1006,(R (R Z4855 u56 56) u120 120),Z1006,Z1006⟩,⟨(R Z1653 u80 80),Z5464,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),Z6658,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z372,Z4062,(R Z7784 u99 99),Z372⟩,⟨Z1180,(R (R Z4987 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u109 Z1905 109),(R Z5717 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z6862 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z541,(R Z4294 u84 84),Z541,Z541⟩,⟨Z1346,(R (R Z5153 u56 56) u120 120),Z1346,Z1346⟩,⟨(R Z2082 u120 120),Z6010,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3207 u125 125),Z7095,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,Z7502,(R u1 Z41 1)⟩,⟨(R u16 Z797 16),(R (R Z4768 u79 79) u84 84),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1494 93),(R Z5322 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z281,Z3825,Z7618,Z281⟩,⟨Z1102,Z4889,Z1102,Z1102⟩,⟨Z1736,(R Z5534 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6723,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4130,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1201,(R Z5031 u103 103),Z1201,Z1201⟩,⟨Z1947,(R (R Z5748 u56 56) u120 120),Z1947,Z1947⟩,⟨(R u49 Z2895 49),Z6947,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4354 u56 56) u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1374,(R (R Z5198 u79 79) u84 84),Z1374,Z1374⟩,⟨Z2170,Z6082,Z2170,Z2170⟩,⟨Z3306,Z7158,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7520,(R u65 Z115 65)⟩,⟨(R (R Z930 u66 66) u84 84),(R Z4789 u84 84),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u93 Z1530 93),(R Z5367 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6482,Z2382,Z2382⟩⟩,⟨⟨Z320,Z3978,Z7673,Z320⟩,⟨Z1132,Z4919,Z1132,Z1132⟩,⟨Z1819,(R (R Z5594 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6798,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z471,(R (R Z4176 u56 56) u120 120),Z471,Z471⟩,⟨Z1235,(R Z5068 u79 79),Z1235,Z1235⟩,⟨Z1973,(R (R Z5807 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2991,Z6977,Z2991,Z2991⟩⟩,⟨⟨Z599,(R Z4524 u103 103),Z599,Z599⟩,⟨Z1401,(R Z5229 u79 79),Z1401,Z1401⟩,⟨(R u44 Z2198 44),Z6154,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3357,Z7224,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z167,Z3644,Z7540,Z167⟩,⟨Z990,Z4820,Z990,Z990⟩,⟨(R u93 Z1581 93),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z6558,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z356,Z4012,Z7724,Z356⟩,⟨Z1153,(R Z4941 u84 84),Z1153,Z1153⟩,⟨(R u44 Z1835 44),(R Z5655 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 Z2648 60),Z6824,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z504,(R (R (R Z4240 u56 56) u79 79) u120 120),Z504,Z504⟩,⟨Z1307,(R (R Z5111 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2034,(R (R Z5864 u56 56) u120 120),Z2034,Z2034⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7028,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4632 u103 103),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u60 Z1420 60),(R (R Z5260 u79 79) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6237,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3412,Z7308,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z7489,(R u65 Z26 65)⟩,⟨(R u16 Z785 16),(R (R Z4747 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1473 29),(R Z5296 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6358,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z255,Z3756,Z7573,Z255⟩,⟨Z1013,Z4863,Z1013,Z1013⟩,⟨(R Z1658 u80 80),Z5474,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2516 113),Z6678,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z383,Z4088,Z7805,Z383⟩,⟨Z1186,Z5005,Z1186,Z1186⟩,⟨Z1924,(R Z5726 u103 103),Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6875,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z548,(R Z4306 u84 84),Z548,Z548⟩,⟨Z1350,(R Z5167 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2122 109),(R Z6026 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z3243 127),Z7112,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,Z7507,(R u1 Z45 1)⟩,⟨(R u16 Z803 16),(R Z4772 u79 79),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1501 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z289,Z3861,(R Z7626 u64 64),Z289⟩,⟨Z1111,(R (R Z4899 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1755,(R Z5543 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6734,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1206,(R (R Z5038 u56 56) u120 120),Z1206,Z1206⟩,⟨Z1954,(R (R Z5757 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u113 Z2934 113),Z6951,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4390 u103 103),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1383,(R (R Z5203 u79 79) u84 84),Z1383,Z1383⟩,⟨Z2181,(R Z6098 u64 64),Z2181,Z2181⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7526,(R u65 Z126 65)⟩,⟨Z936,(R Z4793 u84 84),Z936,Z936⟩,⟨(R u93 Z1534 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),(R Z6498 u99 99),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z325,(R Z3983 u79 79),Z7680,Z325⟩,⟨Z1137,(R Z4925 u79 79),Z1137,Z1137⟩,⟨(R u44 Z1823 44),Z5603,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2587 49),(R Z6805 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z480,(R Z4196 u79 79),Z480,Z480⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5074 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1982,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1982,Z1982⟩,⟨(R Z2995 u124 124),Z6987,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4536,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1407,(R Z5235 u79 79),Z1407,Z1407⟩,⟨Z2231,Z6170,Z2231,Z2231⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z185,Z3651,Z7544,Z185⟩,⟨Z994,Z4829,Z994,Z994⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2491 49),(R Z6578 u99 99),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z360,Z4025,(R Z7735 u99 99),Z360⟩,⟨Z1158,(R Z4945 u84 84),Z1158,Z1158⟩,⟨Z1856,(R (R Z5668 u56 56) u120 120),Z1856,Z1856⟩,⟨(R (R Z2677 u84 84) u120 120),Z6833,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4260 u84 84),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1323,(R (R Z5123 u56 56) u120 120),Z1323,Z1323⟩,⟨(R Z2053 u56 56),Z5954,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7082,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z714,Z4666,Z714,Z714⟩,⟨(R u60 Z1426 60),(R Z5266 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2253 44),Z6246,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3424,Z7312,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,Z7493,(R u65 Z30 65)⟩,⟨(R u16 Z789 16),Z4754,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1484 93),(R Z5305 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6378,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z267,Z3793,Z7582,Z267⟩,⟨(R u93 Z1070 93),(R (R Z4872 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5490 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6690,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z391,Z4104,(R Z7836 u64 64),Z391⟩,⟨Z1192,Z5010,Z1192,Z1192⟩,⟨Z1935,Z5732,Z1935,Z1935⟩,⟨(R Z2786 u120 120),Z6889,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z562,Z4330,Z562,Z562⟩,⟨Z1356,(R (R Z5179 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u44 Z2138 44),Z6046,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7127 u64 64),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R Z7511 u64 64),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4777 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5345 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R Z6446 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z296 u66 66),Z3874,Z7640,(R Z296 u66 66)⟩,⟨Z1118,Z4910,Z1118,Z1118⟩,⟨(R Z1763 u66 66),(R Z5559 u103 103),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u113 Z2553 113),Z6742,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4158 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1213,(R (R Z5052 u56 56) u120 120),Z1213,Z1213⟩,⟨Z1963,(R (R Z5770 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u60 Z2958 60),Z6956,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z579,(R (R Z4406 u56 56) u120 120),Z579,Z579⟩,⟨Z1390,(R Z5209 u79 79),Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z6118,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3327,Z7203,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z147,Z3620,(R Z7530 u64 64),Z147⟩,⟨Z960,Z4800,Z960,Z960⟩,⟨Z1553,(R (R (R Z5378 u56 56) u84 84) u120 120),Z1553,Z1553⟩,⟨Z2435,Z6518,Z2435,Z2435⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3990,(R Z7688 u99 99),(R (R Z348 u79 79) u103 103)⟩,⟨Z1143,(R Z4930 u79 79),Z1143,Z1143⟩,⟨(R u44 Z1827 44),(R (R Z5621 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2591 49),Z6812,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z485,(R Z4220 u79 79),Z485,Z485⟩,⟨Z1254,(R (R Z5080 u84 84) u103 103),Z1254,Z1254⟩,⟨Z1987,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1987,Z1987⟩,⟨(R u60 Z3009 60),(R Z7003 u99 99),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z618,(R (R Z4576 u56 56) u120 120),Z618,Z618⟩,⟨Z1411,(R Z5240 u79 79),Z1411,Z1411⟩,⟨(R (R Z2239 u99 99) u108 108),Z6190,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3378,Z7278,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3689,Z7554,(R (R Z191 u66 66) u84 84)⟩,⟨Z998,Z4836,Z998,Z998⟩,⟨(R Z1628 u64 64),(R Z5423 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2498 49),(R Z6594 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4036 u56 56) u120 120),Z7754,(R u16 Z364 16)⟩,⟨Z1169,Z4955,Z1169,Z1169⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5694 u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u49 Z2682 49),Z6842,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,(R Z4274 u84 84),Z519,Z519⟩,⟨Z1331,Z5139,Z1331,Z1331⟩,⟨Z2067,Z5974,Z2067,Z2067⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7086 u99 99),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4714 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1433 60),(R (R (R Z5273 u56 56) u79 79) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6262,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3456,Z7317,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z7356,(R u1 Z5 1)⟩,⟨(R u16 Z778 16),Z4737,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1451,(R (R Z5286 u79 79) u103 103),Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6286,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,Z7559,(R u65 Z226 65)⟩,⟨Z1003,(R Z4851 u103 103),Z1003,Z1003⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨(R u113 Z2509 113),Z6618,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z369,(R Z4056 u79 79),(R Z7770 u99 99),Z369⟩,⟨Z1175,(R (R Z4975 u56 56) u120 120),Z1175,Z1175⟩,⟨(R Z1870 u108 108),Z5712,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2726 113),(R Z6851 u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z534,(R (R Z4284 u84 84) u103 103),Z534,Z534⟩,⟨Z1341,(R Z5149 u103 103),Z1341,Z1341⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5994 u99 99),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3183,Z7092,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,Z7499,(R u1 Z38 1)⟩,⟨(R u16 Z794 16),Z4762,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1490 93),(R Z5317 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z6398 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z275,Z3821,(R Z7597 u99 99),Z275⟩,⟨Z1091,Z4884,Z1091,Z1091⟩,⟨Z1733,(R (R Z5517 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2526 49),Z6718,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4124 u79 79),Z7846,(R Z401 u80 80)⟩,⟨Z1198,(R (R Z5025 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1943,Z5741,Z1943,Z1943⟩,⟨(R u127 Z2831 127),(R Z6900 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z567,Z4346,Z567,Z567⟩,⟨Z1362,(R (R Z5195 u79 79) u84 84),Z1362,Z1362⟩,⟨(R u44 Z2152 44),(R Z6066 u99 99),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3293 127),Z7146,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3582,Z7517,(R u1 Z102 1)⟩,⟨Z904,(R Z4784 u84 84),Z904,Z904⟩,⟨(R u93 Z1527 93),(R Z5363 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6470,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z309,Z3879,(R Z7655 u99 99),Z309⟩,⟨Z1124,Z4915,Z1124,Z1124⟩,⟨Z1789,(R (R Z5577 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨(R Z1226 u56 56),(R Z5063 u79 79),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨Z2979,(R Z6973 u99 99),Z2979,Z2979⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4454 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1395,(R Z5224 u79 79),Z1395,Z1395⟩,⟨(R u44 Z2191 44),Z6138,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3352,Z7209,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z164,Z3639,(R Z7536 u99 99),Z164⟩,⟨(R Z985 u84 84),Z4815,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,Z6546,Z2475,Z2475⟩⟩,⟨⟨Z353,Z4006,Z7718,Z353⟩,⟨Z1148,(R Z4937 u84 84),Z1148,Z1148⟩,⟨(R u44 Z1832 44),(R (R Z5643 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2614 113),(R Z6820 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z497,(R Z4234 u79 79),Z497,Z497⟩,⟨(R u93 Z1292 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R (R Z5848 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z3049 u124 124),Z7022,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4606 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,(R Z5252 u79 79),Z1416,Z1416⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6214,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3386,(R Z7286 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7383,(R u1 Z18 1)⟩,⟨(R u16 Z782 16),Z4744,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5292 u79 79),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z6353,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R Z7565 u64 64),(R u65 Z239 65)⟩,⟨Z1007,Z4857,Z1007,Z1007⟩,⟨(R Z1655 u80 80),Z5467,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6662,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z373 16),Z4070,(R (R Z7786 u64 64) u99 99),(R u16 Z373 16)⟩,⟨Z1181,(R (R Z4998 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u109 Z1906 109),(R (R Z5721 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z6869,Z2770,Z2770⟩⟩,⟨⟨Z542,(R Z4296 u84 84),Z542,Z542⟩,⟨Z1347,Z5158,Z1347,Z1347⟩,⟨(R u45 Z2084 45),Z6014,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3208 u125 125),Z7096,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R Z7503 u99 99),(R u1 Z42 1)⟩,⟨(R u16 Z798 16),(R Z4769 u79 79),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u93 Z1496 93),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R Z6414 u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z282,Z3830,Z7620,Z282⟩,⟨Z1105,(R (R Z4890 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1737,Z5535,Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6725,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4132,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1202,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1202,Z1202⟩,⟨Z1948,(R Z5753 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2921 113),Z6948,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4356 u56 56) u120 120),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1380,(R (R (R Z5200 u79 79) u84 84) u103 103),Z1380,Z1380⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨(R (R Z3316 u120 120) u124 124),Z7160,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R Z7522 u99 99),(R u65 Z116 65)⟩,⟨(R Z931 u84 84),(R Z4790 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),(R Z5368 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6486,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z321,Z3980,Z7676,Z321⟩,⟨Z1133,(R (R Z4921 u79 79) u84 84),Z1133,Z1133⟩,⟨(R u44 Z1820 44),(R Z5600 u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z472,Z4182,Z472,Z472⟩,⟨Z1241,(R (R (R Z5069 u56 56) u79 79) u120 120),Z1241,Z1241⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2992,Z6979,Z2992,Z2992⟩⟩,⟨⟨Z605,Z4528,Z605,Z605⟩,⟨Z1402,(R Z5230 u79 79),Z1402,Z1402⟩,⟨(R u44 Z2199 44),Z6158,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3359,Z7232,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z172,Z3645,Z7541,Z172⟩,⟨Z991,(R (R Z4822 u56 56) u120 120),Z991,Z991⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5401 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6562,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z357,Z4016,Z7725,Z357⟩,⟨Z1154,(R Z4942 u84 84),Z1154,Z1154⟩,⟨(R u44 Z1836 44),Z5656,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2651 u56 56),Z6826,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z506 u66 66),(R Z4254 u84 84),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1315,Z5118,Z1315,Z1315⟩,⟨Z2041,Z5899,Z2041,Z2041⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7029,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u16 Z686 16),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u60 Z1422 60),(R Z5261 u79 79),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u44 Z2249 44),Z6238,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3413,Z7309,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7490,(R u65 Z27 65)⟩,⟨(R u16 Z786 16),(R Z4751 u79 79),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6362,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z261,Z3763,Z7575,Z261⟩,⟨Z1015,(R (R Z4864 u56 56) u120 120),Z1015,Z1015⟩,⟨Z1659,(R (R Z5477 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z6681,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z385,Z4094,Z7808,Z385⟩,⟨Z1187,Z5006,Z1187,Z1187⟩,⟨Z1925,(R Z5727 u103 103),Z1925,Z1925⟩,⟨(R Z2782 u120 120),Z6876,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z559 u79 79),Z4314,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1353,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z6030,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3244 127),Z7113,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7508,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4773 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5334 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6434,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z293,Z3866,(R Z7634 u99 99),Z293⟩,⟨Z1114,(R Z4904 u79 79),Z1114,Z1114⟩,⟨(R Z1760 u66 66),(R (R Z5547 u56 56) u120 120),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2550 113),Z6735,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4150,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1207,Z5042,Z1207,Z1207⟩,⟨Z1956,(R Z5762 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2939 113),Z6953,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4392 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1384,(R (R (R (R Z5204 u56 56) u79 79) u84 84) u120 120),Z1384,Z1384⟩,⟨Z2182,Z6102,Z2182,Z2182⟩,⟨Z3320,(R Z7166 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,Z7527,(R u65 Z128 65)⟩,⟨Z941,(R Z4794 u84 84),Z941,Z941⟩,⟨(R u93 Z1535 93),(R Z5375 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6502,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z329,(R Z3984 u79 79),Z7685,Z329⟩,⟨Z1138,(R Z4926 u79 79),Z1138,Z1138⟩,⟨Z1824,(R (R Z5604 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6806,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z481,(R Z4202 u79 79),Z481,Z481⟩,⟨(R Z1251 u120 120),(R Z5075 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1983,(R Z5823 u103 103),Z1983,Z1983⟩,⟨(R Z2996 u124 124),(R Z6991 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4538 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1408,(R Z5236 u79 79),Z1408,Z1408⟩,⟨(R (R Z2236 u99 99) u108 108),Z6178,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3373,(R Z7248 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3675,(R Z7545 u64 64),(R (R Z188 u66 66) u84 84)⟩,⟨Z995,Z4831,Z995,Z995⟩,⟨Z1606,(R Z5410 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2492 49),(R Z6582 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z361 16),Z4030,(R Z7736 u99 99),(R u16 Z361 16)⟩,⟨Z1160,(R Z4946 u84 84),Z1160,Z1160⟩,⟨Z1857,(R (R Z5676 u56 56) u120 120),Z1857,Z1857⟩,⟨(R (R Z2678 u84 84) u124 124),Z6834,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z511 u66 66),(R Z4262 u84 84),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1327,Z5125,Z1327,Z1327⟩,⟨(R Z2054 u56 56),Z5958,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7083,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z715,(R (R Z4694 u56 56) u120 120),Z715,Z715⟩,⟨Z1427,(R (R Z5269 u79 79) u103 103),Z1427,Z1427⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6250,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3427,Z7314,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,Z7495,(R u65 Z31 65)⟩,⟨(R u16 Z790 16),Z4755,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6382,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z268,Z3794,Z7583,Z268⟩,⟨(R u93 Z1076 93),(R Z4877 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5492,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6694,Z2522,Z2522⟩⟩,⟨⟨Z392,(R (R Z4106 u56 56) u120 120),Z7840,Z392⟩,⟨Z1193,(R Z5013 u103 103),Z1193,Z1193⟩,⟨Z1936,Z5733,Z1936,Z1936⟩,⟨Z2787,Z6890,Z2787,Z2787⟩⟩,⟨⟨(R Z563 u79 79),Z4334,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1357,(R (R Z5183 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2145,Z6050,Z2145,Z2145⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7128 u99 99),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7512,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4778 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5347 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6450,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z298 u66 66),Z3875,Z7641,(R Z298 u66 66)⟩,⟨Z1119,Z4911,Z1119,Z1119⟩,⟨Z1770,(R Z5560 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z6743,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4160 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1215,(R (R Z5057 u79 79) u84 84),Z1215,Z1215⟩,⟨Z1965,Z5774,Z1965,Z1965⟩,⟨(R u60 Z2959 60),Z6957,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4430,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1391,(R Z5211 u79 79),Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z6122,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3328,Z7204,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3632,(R Z7531 u99 99),Z158⟩,⟨Z962,Z4802,Z962,Z962⟩,⟨(R u29 Z1554 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6522,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R Z349 u103 103),Z3991,Z7689,(R Z349 u103 103)⟩,⟨Z1144,(R Z4931 u79 79),Z1144,Z1144⟩,⟨Z1828,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6813,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z486,(R (R Z4222 u79 79) u103 103),Z486,Z486⟩,⟨(R u29 Z1255 29),(R Z5081 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1989,Z5838,Z1989,Z1989⟩,⟨(R Z3025 u63 63),(R Z7004 u99 99),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4589 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R Z5242 u79 79),Z1412,Z1412⟩,⟨(R (R Z2240 u99 99) u108 108),Z6194,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3380,Z7280,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z3690,Z7555,(R (R Z193 u66 66) u84 84)⟩,⟨Z999,(R Z4841 u103 103),Z999,Z999⟩,⟨Z1637,(R (R Z5427 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u49 Z2505 49),(R (R Z6598 u64 64) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z365,Z4042,Z7756,Z365⟩,⟨Z1170,Z4957,Z1170,Z1170⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5698 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z525,(R Z4276 u84 84),Z525,Z525⟩,⟨Z1333,(R Z5140 u103 103),Z1333,Z1333⟩,⟨Z2069,Z5978,Z2069,Z2069⟩,⟨Z3158,Z7087,Z3158,Z3158⟩⟩,⟨⟨(R Z721 u80 80),Z4733,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1434,(R Z5278 u79 79),Z1434,Z1434⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6270,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3458,Z7318,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R Z7362 u99 99),(R u1 Z6 1)⟩,⟨(R u16 Z779 16),Z4740,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5287 u79 79) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6290 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R Z7560 u64 64),(R u65 Z227 65)⟩,⟨Z1004,Z4852,Z1004,Z1004⟩,⟨Z1647,(R (R Z5460 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u113 Z2510 113),Z6622,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4058 u84 84),(R (R Z7775 u64 64) u99 99),(R u16 Z370 16)⟩,⟨Z1177,Z4980,Z1177,Z1177⟩,⟨(R u45 Z1873 45),(R (R Z5713 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2731 u125 125),(R (R Z6855 u64 64) u99 99),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z536,(R Z4286 u84 84),Z536,Z536⟩,⟨Z1344,Z5151,Z1344,Z1344⟩,⟨(R (R Z2080 u103 103) u120 120),Z5998,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3195,Z7093,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R Z7500 u64 64),(R u1 Z39 1)⟩,⟨(R u16 Z795 16),Z4763,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1491 93),(R Z5318 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6402,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z276,Z3823,(R Z7599 u99 99),Z276⟩,⟨Z1095,(R (R Z4885 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1734,(R Z5524 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6719,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z402,(R Z4126 u84 84),(R Z7847 u64 64),Z402⟩,⟨Z1199,(R Z5029 u103 103),Z1199,Z1199⟩,⟨Z1945,(R (R Z5743 u56 56) u120 120),Z1945,Z1945⟩,⟨(R (R Z2836 u103 103) u120 120),Z6918,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z569 44),Z4348,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1368,(R (R Z5196 u79 79) u84 84),Z1368,Z1368⟩,⟨Z2156,Z6070,Z2156,Z2156⟩,⟨(R u127 Z3294 127),Z7147,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7518,(R u1 Z103 1)⟩,⟨Z906,(R Z4785 u84 84),Z906,Z906⟩,⟨(R u93 Z1528 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z6474,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z310,Z3881,(R Z7657 u99 99),Z310⟩,⟨Z1127,Z4916,Z1127,Z1127⟩,⟨Z1791,Z5579,Z1791,Z1791⟩,⟨Z2574,Z6794,Z2574,Z2574⟩⟩,⟨⟨Z460,Z4172,Z460,Z460⟩,⟨Z1229,(R (R Z5065 u79 79) u103 103),Z1229,Z1229⟩,⟨Z1971,(R (R Z5798 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2989,Z6974,Z2989,Z2989⟩⟩,⟨⟨Z593,Z4462,Z593,Z593⟩,⟨Z1396,(R (R Z5227 u79 79) u103 103),Z1396,Z1396⟩,⟨(R u44 Z2194 44),Z6146,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3353,Z7210,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z165,Z3641,(R Z7537 u99 99),Z165⟩,⟨(R Z986 u84 84),(R Z4818 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5397 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6550,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z354,Z4008,Z7720,Z354⟩,⟨Z1149,(R Z4938 u84 84),Z1149,Z1149⟩,⟨(R u44 Z1833 44),Z5645,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2616 113),Z6821,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z498,(R Z4236 u79 79),Z498,Z498⟩,⟨(R u93 Z1293 93),Z5104,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2031,(R (R Z5853 u56 56) u120 120),Z2031,Z2031⟩,⟨(R u60 Z3054 60),Z7024,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z671,(R Z4625 u103 103),Z671,Z671⟩,⟨(R u60 Z1417 60),(R (R (R Z5254 u56 56) u79 79) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2246 44),Z6218,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3388,(R Z7291 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7390,(R u65 Z24 65)⟩,⟨(R u16 Z783 16),Z4745,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5293 u79 79),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6354,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z244,Z3739,Z7567,Z244⟩,⟨Z1008,(R Z4860 u103 103),Z1008,Z1008⟩,⟨(R Z1656 u80 80),(R (R Z5469 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),Z6666,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z380,Z4078,(R Z7789 u99 99),Z380⟩,⟨Z1182,Z5002,Z1182,Z1182⟩,⟨(R u109 Z1917 109),Z5723,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,Z6871,Z2779,Z2779⟩⟩,⟨⟨Z546,(R (R (R Z4298 u56 56) u84 84) u120 120),Z546,Z546⟩,⟨Z1348,Z5160,Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z6018,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3209 u125 125),Z7107,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z7504,(R u1 Z43 1)⟩,⟨(R u16 Z799 16),(R Z4770 u79 79),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5329 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2336 45),Z6418,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z287,Z3854,(R Z7622 u64 64),Z287⟩,⟨Z1107,(R (R Z4894 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1749,(R (R Z5538 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z6726,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1203,Z5036,Z1203,Z1203⟩,⟨Z1949,Z5755,Z1949,Z1949⟩,⟨(R u113 Z2927 113),Z6949,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z573,Z4362,Z573,Z573⟩,⟨Z1381,(R (R Z5201 u79 79) u84 84),Z1381,Z1381⟩,⟨Z2179,Z6090,Z2179,Z2179⟩,⟨Z3317,(R Z7162 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7523,(R u65 Z117 65)⟩,⟨(R (R Z932 u66 66) u84 84),(R (R Z4791 u84 84) u103 103),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u93 Z1532 93),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),(R Z6490 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z322,(R Z3981 u79 79),(R Z7677 u64 64),Z322⟩,⟨Z1134,(R Z4922 u79 79),Z1134,Z1134⟩,⟨Z1821,Z5601,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,(R (R Z4190 u79 79) u84 84),Z475,Z475⟩,⟨(R Z1248 u84 84),(R Z5071 u79 79),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1975,(R (R Z5812 u56 56) u120 120),Z1975,Z1975⟩,⟨(R Z2993 u124 124),Z6984,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4532,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1404,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1404,Z1404⟩,⟨Z2204,Z6159,Z2204,Z2204⟩,⟨Z3368,Z7235,Z3368,Z3368⟩⟩⟩,⟨⟨⟨Z174,Z3647,Z7542,Z174⟩,⟨Z992,Z4824,Z992,Z992⟩,⟨(R u93 Z1590 93),(R Z5403 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6566 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4018 u103 103),Z7730,(R u16 Z358 16)⟩,⟨Z1155,(R Z4943 u84 84),Z1155,Z1155⟩,⟨Z1837,(R (R Z5659 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6828 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4256 u84 84),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1321,Z5120,Z1321,Z1321⟩,⟨(R Z2051 u56 56),Z5935,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7039,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z688,Z4649,Z688,Z688⟩,⟨(R u60 Z1423 60),(R Z5263 u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6239,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3417,Z7310,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,Z7491,(R u65 Z28 65)⟩,⟨(R u16 Z787 16),(R Z4752 u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1477 29),(R Z5301 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z6366 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z262,Z3765,(R Z7577 u64 64),Z262⟩,⟨Z1042,(R Z4868 u103 103),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6682,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z386,Z4096,Z7810,Z386⟩,⟨Z1190,Z5007,Z1190,Z1190⟩,⟨Z1928,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1928,Z1928⟩,⟨(R Z2783 u120 120),Z6878,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4316,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1354,(R (R Z5174 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2133,Z6034,Z2133,Z2133⟩,⟨(R u127 Z3245 127),Z7115,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z7509,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4774 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5335 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6438,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z294 u66 66),Z3868,Z7637,(R Z294 u66 66)⟩,⟨Z1116,(R Z4905 u84 84),Z1116,Z1116⟩,⟨(R Z1761 u66 66),(R Z5551 u103 103),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2551 113),Z6736,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1209,(R (R Z5043 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1957,(R Z5763 u103 103),Z1957,Z1957⟩,⟨(R Z2942 u125 125),Z6954,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u16 Z577 16),Z4396,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1385,(R (R Z5206 u79 79) u84 84),Z1385,Z1385⟩,⟨(R Z2183 u108 108),Z6106,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3321,Z7174,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3615,Z7528,(R Z139 u99 99)⟩,⟨Z957,(R (R (R Z4795 u56 56) u84 84) u120 120),Z957,Z957⟩,⟨(R u93 Z1536 93),(R Z5376 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6510,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z332,(R Z3986 u84 84),(R Z7686 u64 64),Z332⟩,⟨Z1140,(R Z4927 u79 79),Z1140,Z1140⟩,⟨Z1825,Z5606,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z482,(R Z4210 u79 79),Z482,Z482⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5078 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1984,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1984,Z1984⟩,⟨(R Z2998 u124 124),(R Z6992 u99 99),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4540 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1409,(R Z5238 u79 79),Z1409,Z1409⟩,⟨(R (R Z2237 u99 99) u108 108),Z6182,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3375,Z7251,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3677,Z7552,(R Z189 u66 66)⟩,⟨Z996,Z4833,Z996,Z996⟩,⟨(R u16 Z1620 16),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2493 49),(R Z6586 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u16 Z362 16),Z4032,(R (R Z7740 u64 64) u99 99),(R u16 Z362 16)⟩,⟨Z1165,(R Z4947 u84 84),Z1165,Z1165⟩,⟨Z1860,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1860,Z1860⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6839 u99 99),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z512,(R Z4266 u84 84),Z512,Z512⟩,⟨Z1329,(R (R Z5134 u56 56) u120 120),Z1329,Z1329⟩,⟨(R Z2055 u56 56),Z5962,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7084,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4696 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5271 u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u44 Z2255 44),Z6254,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3454,Z7315,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3512,Z7496,(R (R u65 Z34 65) u66 66)⟩,⟨(R u16 Z791 16),Z4757,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1486 93),(R Z5313 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6386,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z269,Z3799,Z7585,Z269⟩,⟨(R u93 Z1077 93),(R Z4878 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5495 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6698 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z395,(R (R Z4108 u56 56) u120 120),(R Z7841 u64 64),Z395⟩,⟨Z1195,Z5015,Z1195,Z1195⟩,⟨Z1937,(R (R Z5734 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R Z2809 u56 56) u63 63),Z6893,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z564 u79 79),Z4336,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1358,(R (R Z5188 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2147 44),Z6054,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7131,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R Z7513 u99 99),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4779 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5350 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6454,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z299 u66 66),Z3876,(R Z7643 u99 99),(R Z299 u66 66)⟩,⟨Z1120,Z4912,Z1120,Z1120⟩,⟨Z1786,(R Z5561 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2555 113),Z6745,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1218,(R Z5058 u79 79),Z1218,Z1218⟩,⟨Z1966,(R (R Z5779 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u60 Z2962 60),Z6959,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4442,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1392,(R Z5216 u79 79),Z1392,Z1392⟩,⟨Z2187,Z6126,Z2187,Z2187⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3633,(R Z7533 u99 99),Z161⟩,⟨Z979,(R Z4805 u103 103),Z979,Z979⟩,⟨(R u29 Z1555 29),(R Z5385 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2450 16),(R Z6530 u64 64),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3994,Z7691,(R (R Z350 u79 79) u103 103)⟩,⟨Z1145,(R Z4932 u79 79),Z1145,Z1145⟩,⟨(R u44 Z1829 44),Z5633,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2603 113),Z6815,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,(R (R Z4224 u79 79) u103 103),Z488,Z488⟩,⟨(R u93 Z1281 93),(R Z5082 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1994,(R (R Z5839 u56 56) u120 120),Z1994,Z1994⟩,⟨(R u127 Z3037 127),Z7010,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4590 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1413,Z1413⟩,⟨(R Z2241 u99 99),(R Z6198 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3382,(R Z7282 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3691,(R Z7556 u64 64),(R u1 Z195 1)⟩,⟨Z1000,Z4843,Z1000,Z1000⟩,⟨Z1639,Z5434,Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z6606,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z366,Z4050,(R Z7758 u64 64),Z366⟩,⟨Z1171,Z4961,Z1171,Z1171⟩,⟨(R Z1867 u99 99),(R (R Z5703 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2714 113),Z6845,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z528,(R Z4278 u84 84),Z528,Z528⟩,⟨Z1335,Z5141,Z1335,Z1335⟩,⟨Z2071,Z5982,Z2071,Z2071⟩,⟨(R Z3180 u64 64),Z7089,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z722,(R Z4734 u79 79),Z722,Z722⟩,⟨Z1440,(R Z5279 u79 79),Z1440,Z1440⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6274,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3460,(R Z7319 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36819 ok36819)
