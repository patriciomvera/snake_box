import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s24378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864774695835664408) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 918844288031850560) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 1098979475960266808) (lf 1581121) (lf 1581121)) (lf 128108541542600)) (node (node (lf 9740205143287027277828) (lf 123158724673603) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15772016811) (lf 17180983304) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 1153040265150922822) (lf 128107668906183) (lf 128107668906183)) (lf 16577880247)) (node (node (lf 9346855575561) (lf 6715425574329711493144) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717969971) (lf 118756785979406) (lf 7717969971) (lf 7717969971)) (lf 1098997070629994644) (lf 3408145)) (node (node (lf 118209782161559) (lf 918834391084875820) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 2097328) (lf 35737953558553) (lf 35737953558553)) (lf 141302345441489) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 123156242350110) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 123158724722760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 1098987172541661254) (lf 581699) (lf 581699)) (lf 15906726061)) (node (node (lf 13624500363) (lf 6715299469142098378768) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 936856483759947784) (lf 130304007577765) (lf 130304007577765)) (lf 8560262142083443753096) (lf 1693418338862694456)) (node (node (lf 1543675923) (lf 963882480644571160) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 118757188632596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441649815) (lf 3391773)) (node (node (lf 48929945346057) (lf 1008923975818592300) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 17181474884) (lf 864792845495992472) (lf 864792845495992472)) (lf 1925315) (lf 3424599))) (node (node (node (lf 11074117765) (lf 819750800632234030) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 10403102742) (lf 15637733541) (lf 15637733541)) (node (lf 7822338331541218279556) (lf 140753461706862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449976937)) (node (node (lf 918813498284261508) (lf 918833289694183440) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142328850567594852366) (lf 1153040260990173192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1062963875027648652) (lf 17248805055)) (node (node (lf 117110136283283) (lf 7084360459103108497438) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 127553416003606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401625) (lf 3211559)) (node (node (lf 119309428007049) (lf 123156979892270) (lf 119309428007049) (lf 119309428007049)) (node (lf 1400987) (lf 134154915053656) (lf 1400987) (lf 1400987)) (lf 15638241477) (lf 3482023))) (node (node (node (lf 9597689991) (lf 123157516566563) (lf 9597689991) (lf 9597689991)) (node (lf 828759099600830600) (lf 76974940848136) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 1071971073677705284) (lf 57729259987013) (lf 57729259987013)) (lf 7852564533)) (node (node (lf 43433863667727) (lf 116561923932176) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 135249326424076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16309215443) (lf 3260675)) (node (node (lf 47830433718279) (lf 1008916278297559070) (lf 47830433718279) (lf 47830433718279)) (node (lf 101717107957911) (lf 108862791794726) (lf 101717107957911) (lf 101717107957911)) (lf 1008925627771322520) (lf 3359031)) (node (node (lf 122606218043535) (lf 123158993993780) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592311) (lf 114361021808678) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 774708755769425936)))) (node (node (node (node (lf 1204357) (lf 123156242300952) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 116561924325440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 972885283463430212) (lf 175926223028284) (lf 175926223028284)) (lf 16040960235)) (node (node (lf 9731907717) (lf 15034056771) (lf 9731907717) (lf 9731907717)) (node (lf 59926403964965) (lf 882802293115224072) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 1062977069367787624) (lf 128107132035269) (lf 128107132035269)) (lf 1112522164304265398)) (node (node (lf 149534722326536) (lf 1008905282778464280) (lf 149534722326536) (lf 149534722326536)) (node (lf 12282388627) (lf 135249460641806) (lf 12282388627) (lf 12282388627)) (lf 65426915254295) (lf 3522833)) (node (node (lf 118208171532423) (lf 7896071249239915102252) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 118759604551736) (lf 4362543157) (lf 4362543157)) (lf 843877) (lf 3342661))) (node (node (node (lf 2483101701) (lf 810742501865848876) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 15034056782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 127557308907624) (lf 1728707) (lf 1728707)) (lf 130307497500845)) (node (node (lf 3020005387) (lf 7084261372214724771856) (lf 3020005387) (lf 3020005387)) (node (lf 8707709976289488486564) (lf 1153029265873731592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912724082885) (lf 17248919741)) (node (node (lf 12013723795) (lf 123155503497240) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8781388850795878055956) (lf 101716973740181) (lf 101716973740181)) (lf 135804116164759) (lf 3408159)) (node (node (lf 48932092846089) (lf 7084369475098456277038) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 134153707094086) (lf 516139) (lf 516139)) (lf 8929278100447367282850) (lf 3318163))) (node (node (node (lf 13221798021) (lf 123156979802158) (lf 13221798021) (lf 13221798021)) (node (lf 15637880999) (lf 13288824902) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 972891881070067768) (lf 1630279) (lf 1630279)) (lf 24696963180)) (node (node (lf 918828891648401540) (lf 7379517363785671557136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 7231790286609372577804) (lf 97318524477583) (lf 97318524477583)) (lf 183625824460814) (lf 140753998954686)) (node (node (lf 117110136283269) (lf 1008905283181117470) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 114361021677590) (lf 1499191) (lf 1499191)) (lf 119311441764505) (lf 3375405)) (node (node (lf 7969822186296669536392) (lf 7379517383576880857140) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 135255500439656) (lf 4362575917) (lf 4362575917)) (lf 15906676901) (lf 3277175))) (node (node (node (lf 10134610055) (lf 900825483422752832) (lf 10134610055) (lf 10134610055)) (node (lf 1044936280432230536) (lf 81372987424776) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 8707836088069808390212) (lf 57729259986953) (lf 57729259986953)) (lf 16443547861)) (node (node (lf 87420906365063) (lf 963886878154211344) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702673) (lf 1153029266142167052) (lf 11879702673) (lf 11879702673)) (lf 134704738771155) (lf 3449251)) (node (node (lf 47832447049751) (lf 963857187447881758) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 135251071254566) (lf 100617327796375) (lf 100617327796375)) (lf 1728667) (lf 3506487)) (node (node (lf 999903581552459918) (lf 7379562420672666271798) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 936857585284857894) (lf 4228309023) (lf 4228309023)) (lf 16577847527) (lf 864780748316999696)))) (node (node (node (node (lf 1204359) (lf 783715955963707422) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 123158187851840) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695665) (lf 1098986073030033476) (lf 141300197695665) (lf 141300197695665)) (lf 16040943787)) (node (node (lf 13490069641) (lf 15033983054) (lf 13490069641) (lf 13490069641)) (node (lf 11068532857727317475340) (lf 1044931879700856840) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 1153049062452035672) (lf 128106595131529) (lf 128106595131529)) (lf 7986815065)) (node (node (lf 114910844559503) (lf 7379562404179991855128) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638579237) (lf 936849887092736014) (lf 31339638579237) (lf 31339638579237)) (lf 1540295949653041174) (lf 3211543)) (node (node (lf 7896026205551489900690) (lf 1008916279237083180) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 134152767569976) (lf 101717107974297) (lf 101717107974297)) (lf 1990885) (lf 3342663))) (node (node (node (lf 4630618117) (lf 112161729306668) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 117661971955790) (lf 15503646887) (lf 15503646887)) (node (lf 11953940559313576148996) (lf 17181573296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449960527)) (node (node (lf 95117487743115) (lf 918828891647606800) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 1153030365385375752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130305886871693) (lf 17181868220)) (node (node (lf 1677893651) (lf 7379472335485979164702) (lf 1677893651) (lf 1677893651)) (node (lf 134702322573461) (lf 1153022669609173012) (lf 134702322573461) (lf 134702322573461)) (lf 8191327264458147414166) (lf 3522847)) (node (node (lf 10330573028832560971784) (lf 7896071250339426730030) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548467) (lf 15570960488) (lf 1548467) (lf 1548467)) (lf 7047258149) (lf 3342691))) (node (node (node (lf 1543577607) (lf 98966985883700) (lf 1543577607) (lf 1543577607)) (node (lf 15637815461) (lf 15838961772) (lf 15637815461) (lf 15637815461)) (node (lf 127008023060679) (lf 1107999869891428408) (lf 127008023060679) (lf 127008023060679)) (lf 16577896691)) (node (node (lf 43431850270727) (lf 918839886764048400) (lf 43431850270727) (lf 43431850270727)) (node (lf 131403384971431) (lf 101164465455116) (lf 131403384971431) (lf 131403384971431)) (lf 123709085556881) (lf 2105537)) (node (node (lf 7822230218758660702340) (lf 1008906382692761630) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 1107999867609726998) (lf 34638307581975) (lf 34638307581975)) (lf 123709622493337) (lf 3359023)) (node (node (lf 1269899) (lf 864790089736650804) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 135255903092846) (lf 499757) (lf 499757)) (lf 1892455) (lf 3449251))) (node (node (node (lf 13355901063) (lf 963875879145463872) (lf 13355901063) (lf 13355901063)) (node (lf 3020251147) (lf 101164197019656) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 972891882009591878) (lf 57730333745161) (lf 57730333745161)) (lf 1103514964915290292)) (node (node (lf 96217938911367) (lf 1008893188150378520) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766673) (lf 82472901722126) (lf 106114751766673) (lf 106114751766673)) (lf 134704738771141) (lf 3383707)) (node (node (lf 87421443301523) (lf 1008923974879068190) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 13288996934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843423) (lf 3473723)) (node (node (lf 352291) (lf 900819986267308086) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 1107999868683468838) (lf 12953575583) (lf 12953575583)) (lf 16577781927) (lf 123154966536208)))) (node (node (node (node (lf 1335435) (lf 864777994370547742) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 112163608445000) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151792) (lf 972886382975057990) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315742765)) (node (node (lf 11476770955) (lf 15034122435) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 1107982274484158472) (lf 97318390292621) (lf 97318390292621)) (lf 128107668906121) (lf 7852597305)) (node (node (lf 792713258540826760) (lf 1008911879848329240) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638464533) (lf 82473304375316) (lf 31339638464533) (lf 31339638464533)) (lf 119311441748119) (lf 3473689)) (node (node (lf 13745439023113) (lf 123158993928236) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 13960249412) (lf 12953526453) (lf 12953526453)) (lf 1990887) (lf 3359055))) (node (node (node (lf 9463472261) (lf 123156846370860) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 10402988040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 140751985311832) (lf 117111478853765) (lf 117111478853765)) (lf 7449731119)) (node (node (lf 112709673787525) (lf 7895990169053459496976) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 1098992667415445512) (lf 61026049777679) (lf 61026049777679)) (lf 130305886822541) (lf 17249001695)) (node (node (lf 3556941829) (lf 7084333437505344225310) (lf 3556941829) (lf 3556941829)) (node (lf 134702859460757) (lf 101165136543766) (lf 134702859460757) (lf 134702859460757)) (lf 9076798001593970114710) (lf 3260709)) (node (node (lf 119307280507017) (lf 116561924177966) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 16510484598) (lf 1564843) (lf 1564843)) (lf 7852564517) (lf 3285391))) (node (node (node (lf 2617368583) (lf 123157382455348) (lf 2617368583) (lf 2617368583)) (node (lf 12416589961) (lf 107763951951940) (lf 12416589961) (lf 12416589961)) (node (lf 8486466154191170060422) (lf 8707755023276515573828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577880243)) (node (node (lf 43432789794827) (lf 1008911879311458320) (lf 43432789794827) (lf 43432789794827)) (node (lf 8781505959783715651750) (lf 118756651761676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 123159329702032) (lf 3187075)) (node (node (lf 17044108140563) (lf 7896071241543333707806) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855654) (lf 135250937036836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8265118743802991411352) (lf 3375413)) (node (node (lf 157232243326990) (lf 900818886755680308) (lf 157232243326990) (lf 157232243326990)) (node (lf 12685058221) (lf 17181884534) (lf 12685058221) (lf 12685058221)) (lf 7449927751) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 123158390112320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 118756383326216) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 1098992671576195142) (lf 128106595147973) (lf 128106595147973)) (lf 7986798647)) (node (node (lf 783713206245908618) (lf 1008900884731887640) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3691421747) (lf 11812323342) (lf 3691421747) (lf 3691421747)) (lf 1098997070630109380) (lf 3293449)) (node (node (lf 100615985504407) (lf 918833291573231660) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 15839133804) (lf 1515577) (lf 1515577)) (lf 1826975) (lf 3440961)) (node (node (lf 1400995) (lf 123158994010166) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 972878686393663544) (lf 1564855) (lf 1564855)) (lf 860261) (lf 783715955561054232))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900803493190197272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 954873085050814528) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047702584) (lf 140749837828152) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449976939)) (node (node (lf 9731907719) (lf 123158725681224) (lf 9731907719) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 792724803009429512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 8707908146763358076998) (lf 119310502125705) (lf 119310502125705)) (lf 16577781975)) (node (node (lf 1224988445433233416) (lf 7084360455804573614104) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282405043) (lf 127552879132686) (lf 12282405043) (lf 12282405043)) (lf 1761367) (lf 3440913)) (node (node (lf 100615985488019) (lf 1008906383632285740) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 107764488110136) (lf 4362543159) (lf 4362543159)) (lf 123709958062288) (lf 3178821))) (node (node (node (lf 1089541) (lf 123155906060318) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109418018) (lf 123159531028552) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 1107994371796418630) (lf 1614019) (lf 1614019)) (lf 130307900154029)) (node (node (lf 7453250302387237781643) (lf 7084234350616960499728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 7969876220142187741192) (lf 103915728511117) (lf 103915728511117)) (lf 15772262603) (lf 1693418338057388088)) (node (node (lf 10134659219) (lf 123158993764376) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 127553281785876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804250415255) (lf 3440925)) (node (node (lf 31337759285257) (lf 7084360467899201519662) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 13960265798) (lf 516157) (lf 516157)) (lf 1925283) (lf 3473751))) (node (node (node (lf 13221601413) (lf 864786796906020910) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 1441947) (lf 12416589991) (lf 12416589991)) (node (lf 8412634141899923931268) (lf 936856486981173304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 202317522370664)) (node (node (lf 7527046280383705464964) (lf 7896017190651223769104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594819598) (lf 8707908112678497615880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 61028197523471) (lf 16577847487)) (node (node (lf 99516071190661) (lf 7379508364282998194206) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 134150485868566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973286937) (lf 3260711)) (node (node (lf 828746454143238280) (lf 123159530815534) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295240175770) (lf 135254426697816) (lf 855787295240175770) (lf 855787295240175770)) (lf 15638241445) (lf 3539313))) (node (node (node (lf 10134560903) (lf 123157517459510) (lf 10134560903) (lf 10134560903)) (node (lf 1044936280432230564) (lf 792710509358055432) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 40136939708425) (lf 1098992671441977412) (lf 40136939708425) (lf 40136939708425)) (lf 1675403390463279156)) (node (node (lf 81604190059559036492267526) (lf 123158993698832) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 17181016076) (lf 11879702701) (lf 11879702701)) (lf 14430134419) (lf 3293443)) (node (node (lf 47832447000599) (lf 116561924046878) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 13960003622) (lf 101717107859607) (lf 101717107859607)) (lf 1827027) (lf 3408183)) (node (node (lf 855771350710796430) (lf 123157382545460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 140749300875302) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 783715955024183312)))) (node (node (node (node (lf 1335429) (lf 123155503407128) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 963882483328925760) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028280) (lf 1044942877501489220) (lf 175926223028280) (lf 175926223028280)) (lf 15906726091)) (node (node (lf 10268778629) (lf 15034056899) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 891809492369981448) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 1099008065410072684) (lf 114912455598217) (lf 114912455598217)) (lf 7986913385)) (node (node (lf 97316511015053) (lf 7084369463003828371480) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308953267) (lf 17181032462) (lf 16308953267) (lf 16308953267)) (lf 65426780905495) (lf 3178773)) (node (node (lf 118209782210711) (lf 1008911881190506540) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 127555697705016) (lf 3825639449) (lf 3825639449)) (lf 106994141370981130044981282) (lf 3162439))) (node (node (node (lf 4630585349) (lf 819749701120606252) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 117661972922454) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 129756332163180) (lf 1613893) (lf 1613893)) (lf 15906480301)) (node (node (lf 1140957189) (lf 918821195066097680) (lf 1140957189) (lf 1140957189)) (node (lf 8707655931444491223180) (lf 936857583271591944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 130306155323595) (lf 16443613373)) (node (node (lf 14161207443) (lf 963886878691082264) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 828759098391986196) (lf 134702591025331) (lf 134702591025331)) (lf 135804653068487) (lf 3440927)) (node (node (lf 10330428896601853558792) (lf 1008906383766503470) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417835) (lf 135253218738246) (lf 417835) (lf 417835)) (lf 1876069) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 123158389964846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 1704091) (lf 15637733513) (lf 15637733513)) (node (lf 47834058006599) (lf 1062963873617641528) (lf 47834058006599) (lf 47834058006599)) (lf 24696963176)) (node (node (lf 1171471) (lf 918834389205827600) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 90169349013516) (lf 131403519221927) (lf 131403519221927)) (lf 1504262753983447054) (lf 140753462083774)) (node (node (lf 810731505810817156) (lf 7084369466302363254814) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 936849887629606934) (lf 31339772698647) (lf 31339772698647)) (lf 123709622509769) (lf 3391789)) (node (node (lf 972878684850651272) (lf 918834391621746740) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 532541) (lf 17181769832) (lf 532541) (lf 532541)) (lf 16443547845) (lf 3375481))) (node (node (node (lf 11208351879) (lf 105564055650368) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432214152) (lf 82472499068936) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333745221) (lf 1153040265016705092) (lf 57730333745221) (lf 57730333745221)) (lf 16443547829)) (node (node (lf 96216999387271) (lf 123159530569744) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783057) (lf 1153030365653811212) (lf 106114751783057) (lf 106114751783057)) (lf 134704470319301) (lf 3482023)) (node (node (lf 47832446984199) (lf 123155906150430) (lf 47832446984199) (lf 47832446984199)) (node (lf 135801968320663) (lf 17181229094) (lf 135801968320663) (lf 135801968320663)) (lf 1663131) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 864791189248278582) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 972891879862108198) (lf 4228243487) (lf 4228243487)) (lf 16040911047) (lf 112159849996304)))) (node (node (node (node (lf 1335431) (lf 810737553727979550) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 963886881375436864) (lf 15369412773) (lf 15369412773)) (node (lf 869299194305118384) (lf 1107993272284790852) (lf 869299194305118384) (lf 869299194305118384)) (lf 15772246187)) (node (node (lf 13490135177) (lf 117661971955779) (lf 13490135177) (lf 13490135177)) (node (lf 11068532865973856059404) (lf 1062946278210371592) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 128107668971721) (lf 7986815033)) (node (node (lf 114908697043081) (lf 918839887300919320) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 936856484162600974) (lf 31339638579221) (lf 31339638579221)) (lf 1540295949585793046) (lf 3375385)) (node (node (lf 7896026202252887867526) (lf 112161729396780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 135252279214136) (lf 12953526455) (lf 12953526455)) (lf 1876163) (lf 3375433))) (node (node (node (lf 2483200005) (lf 94568939372588) (lf 2483200005) (lf 2483200005)) (node (lf 15503515783) (lf 15034122318) (lf 15503515783) (lf 15503515783)) (node (lf 1459221259480481796) (lf 1044953872617767000) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7449960495)) (node (node (lf 112709673787531) (lf 7895981161854204739600) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 972891877848842248) (lf 1433647) (lf 1433647)) (lf 130306155323589) (lf 17181802684)) (node (node (lf 3556941843) (lf 918828892587130910) (lf 3556941843) (lf 3556941843)) (node (lf 101716973625493) (lf 8781713109969049321492) (lf 101716973625493) (lf 101716973625493)) (lf 9076798002144061571222) (lf 3178789)) (node (node (lf 84122774184073) (lf 1008911881324724270) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 15839395948) (lf 1548459) (lf 1548459)) (lf 7315693637) (lf 3539307))) (node (node (node (lf 2617319431) (lf 116560313475124) (lf 2617319431) (lf 2617319431)) (node (lf 12416491657) (lf 16375832692) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575462789314) (lf 936857587298123844) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16443662547)) (node (node (lf 25840603766799) (lf 864770298527350800) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 107761535320076) (lf 131403384971407) (lf 131403384971407)) (lf 123709085524113) (lf 17248821441)) (node (node (lf 954862087049461892) (lf 918839887703572510) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65425170161703) (lf 11812503588) (lf 65425170161703) (lf 65425170161703)) (lf 119311307448473) (lf 3408175)) (node (node (lf 156134677839884) (lf 7896071253637961613364) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559221) (lf 17181818990) (lf 12953559221) (lf 12953559221)) (lf 7449944167) (lf 3473785))) (node (node (node (lf 13356032135) (lf 123158187737123) (lf 13356032135) (lf 13356032135)) (node (lf 7181017131) (lf 107761266884616) (lf 7181017131) (lf 7181017131)) (node (lf 12101532535098123534404) (lf 1044949476047650886) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 2023543)) (node (node (lf 6420178585566483398790) (lf 7379472332187444281368) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460881) (lf 936831195394785294) (lf 12953460881) (lf 12953460881)) (lf 119311307415701) (lf 3178761)) (node (node (lf 100615582834835) (lf 918829993038299180) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1704112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321375) (lf 3350935)) (node (node (lf 417827) (lf 954873084379725878) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 882806693846089784) (lf 1581247) (lf 1581247)) (lf 15503777959) (lf 123158389719056)))) (node (node (node (node (lf 1597579) (lf 900806791725080606) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 116561924390984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 1044943977013116998) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7315693613)) (node (node (lf 13624254603) (lf 123159664312355) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 140749300629512) (lf 130304007577771) (lf 130304007577771)) (lf 7969930299079227113608) (lf 7852466233)) (node (node (lf 936828446616682632) (lf 1008916277894905880) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 11812372500) (lf 64325255864357) (lf 64325255864357)) (lf 122610110881991) (lf 3490073)) (node (node (lf 31337759301653) (lf 116559775907884) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 118760409858116) (lf 106115288703129) (lf 106115288703129)) (lf 1892547) (lf 3457359))) (node (node (node (lf 10000343173) (lf 123156845584428) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 96767426232328) (lf 11879637157) (lf 11879637157)) (node (lf 125908377247941) (lf 140753059053672) (lf 125908377247941) (lf 125908377247941)) (lf 16040943791)) (node (node (lf 112711552868493) (lf 1008901983706660880) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142112669538808283150) (lf 1107999866670202888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 936861435992506508) (lf 17249001663)) (node (node (lf 10182836929063844724740) (lf 954858789117739038) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 108861718052886) (lf 134702322458773) (lf 134702322458773)) (lf 1777753) (lf 3309861)) (node (node (lf 119309428007063) (lf 123158993944622) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 2097360) (lf 1564827) (lf 1564827)) (lf 6778560549) (lf 3375473))) (node (node (node (lf 2617434119) (lf 123158390014004) (lf 2617434119) (lf 2617434119)) (node (lf 15637881009) (lf 118759068229720) (lf 15637881009) (lf 15637881009)) (node (lf 1035945575395639430) (lf 1153030369411907652) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1108019665060905138)) (node (node (lf 43433863536651) (lf 954873081829589008) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781442908838841073806) (lf 127552744914956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14430150867) (lf 3195139)) (node (node (lf 47830433718291) (lf 1008911880250982430) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407855638) (lf 17181212708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1008925627905638552) (lf 3391797)) (node (node (lf 157234323775510) (lf 1008916279773954100) (lf 157234323775510) (lf 157234323775510)) (node (lf 1548469) (lf 891809494249029668) (lf 1548469) (lf 1548469)) (lf 7449927719) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 109956397858851) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 127552476479496) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 1107999870830952518) (lf 119311039013063) (lf 119311039013063)) (lf 7986667575)) (node (node (lf 783713206245908614) (lf 918829991696121880) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3557187603) (lf 101164599672846) (lf 3557187603) (lf 3557187603)) (lf 972894631594852500) (lf 3326217)) (node (node (lf 118208171548823) (lf 1008905284120641580) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 15973351534) (lf 35737953558581) (lf 35737953558581)) (lf 123710025179345) (lf 3473729)) (node (node (lf 1466531) (lf 123157516763190) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 1044936280431722552) (lf 12819226783) (lf 12819226783)) (lf 860233) (lf 810737553325326360))))) (node (node (node (node (node (lf 1106053) (lf 116559172534296) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 7896107289032050409536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 891820490170613828) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315742763)) (node (node (lf 10268778631) (lf 14228750371) (lf 10268778631) (lf 10268778631)) (node (lf 1417261) (lf 936839991085285384) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9076843028238220197958) (lf 128106595147913) (lf 128106595147913)) (lf 16577781943)) (node (node (lf 149534722342924) (lf 918833290231054360) (lf 149534722342924) (lf 149534722342924)) (node (lf 12148170899) (lf 129751902421006) (lf 12148170899) (lf 12148170899)) (lf 65426915254343) (lf 3457297)) (node (node (lf 118208171532435) (lf 7379562415175108132908) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 108863999754296) (lf 3825655833) (lf 3825655833)) (lf 140752589668568) (lf 3195205))) (node (node (node (lf 872488965) (lf 123158389833758) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1008923977697640520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 140750777352262) (lf 1630403) (lf 1630403)) (lf 15906676941)) (node (node (lf 1155085) (lf 7895891089861657165840) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 8560172030501967134728) (lf 130304007577741) (lf 130304007577741)) (lf 13758980235) (lf 1693417238545760312)) (node (node (lf 12013707411) (lf 116558433730584) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 135249863294996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804116164807) (lf 3473693)) (node (node (lf 48929945329673) (lf 954862088726413358) (lf 48929945329673) (lf 48929945329673)) (node (lf 499755) (lf 118760544075846) (lf 499755) (lf 499755)) (lf 1990851) (lf 3490135))) (node (node (node (lf 11074183301) (lf 123156979630115) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 12349300792) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 7969876246530466807864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 202317522370664)) (node (node (lf 918828891648401546) (lf 1008905282241593360) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318524510351) (lf 1153049057083326472) (lf 97318524510351) (lf 97318524510351)) (lf 183625824460870) (lf 140753999085790)) (node (node (lf 117108257235077) (lf 954862087652671518) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 135249997512726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622509781) (lf 3309863)) (node (node (lf 972861642219094152) (lf 1008923975952810030) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 130857453863016) (lf 1548349) (lf 1548349)) (lf 16443613413) (lf 3277173))) (node (node (node (lf 11208302727) (lf 123157516673078) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881714614408) (lf 78074452492296) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333745223) (lf 1107999870696734788) (lf 57730333745223) (lf 57730333745223)) (lf 16443662549)) (node (node (lf 87420906365067) (lf 963849490866487312) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524526737) (lf 882802293383659532) (lf 97318524526737) (lf 97318524526737)) (lf 8929188018558074372242) (lf 3326211)) (node (node (lf 30238650327059) (lf 963882481047224350) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 118758396592166) (lf 135802102669479) (lf 135802102669479)) (lf 1827019) (lf 3424567)) (node (node (lf 999886538786652302) (lf 123159530864692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 936849888703348774) (lf 4362592287) (lf 4362592287)) (lf 16577798375) (lf 810737552788455440)))) (node (node (node (node (lf 1597573) (lf 123158389784600) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 123158994092096) (lf 11611185285) (lf 11611185285)) (node (lf 175926223011896) (lf 1062957276011003972) (lf 175926223011896) (lf 175926223011896)) (lf 15906726059)) (node (node (lf 10268844169) (lf 15033720910) (lf 10268844169) (lf 10268844169)) (node (lf 11068316684945203691532) (lf 114361021562888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 1108016364176457838) (lf 128107668906181) (lf 128107668906181)) (lf 7986913369)) (node (node (lf 97316511015049) (lf 7379517368183718068248) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 882802293517877262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1540295949653041222) (lf 3277077)) (node (node (lf 6715326495144419672198) (lf 918844286689673260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 129754720993336) (lf 4362543129) (lf 4362543129)) (lf 1892581) (lf 3211591))) (node (node (node (lf 1409392645) (lf 864785697394393132) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 15034122444) (lf 15503581351) (lf 15503581351)) (node (lf 1459205866317692932) (lf 134154378674292) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1067481769849749676)) (node (node (lf 3020038157) (lf 7895918111459421437968) (lf 3020038157) (lf 3020038157)) (node (lf 8707709976289488486540) (lf 7969885227341442498568) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 114912724082829) (lf 17181868268)) (node (node (lf 7748434236364146507923) (lf 123159530635288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 140749300727828) (lf 99517816152213) (lf 99517816152213)) (lf 135804116066455) (lf 3473695)) (node (node (lf 10330573028832560988180) (lf 918839888777314350) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414164371881738282) (lf 17181491270) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7852597349) (lf 3162467))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 14496784472) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 1071971072872398904) (lf 56630687948871) (lf 56630687948871)) (lf 24696946792)) (node (node (lf 17043571204107) (lf 1008906381753237520) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403519221903) (lf 91268860657676) (lf 131403519221903) (lf 131403519221903)) (lf 123709085556937) (lf 135255903944894)) (node (node (lf 954846693886673028) (lf 7379517371482252951582) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65424767508519) (lf 936856484699471894) (lf 65424767508519) (lf 65424767508519)) (lf 123709622509721) (lf 3457325)) (node (node (lf 1302683) (lf 1008906384169156660) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 135255768875116) (lf 4094074925) (lf 4094074925)) (lf 16443547813) (lf 3408249))) (node (node (node (lf 13355835527) (lf 105558351306816) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 936831194992132104) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 8707908145663846449220) (lf 48933166948361) (lf 48933166948361)) (lf 16443416757)) (node (node (lf 96217938927759) (lf 1008923973939544080) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460909) (lf 1153040261258608652) (lf 12953460909) (lf 12953460909)) (lf 117112149942421) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 963886879093735454) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 12349472824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122059885199514) (lf 3391803)) (node (node (lf 303139) (lf 1008911881861595190) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 1062963872409681958) (lf 12953575607) (lf 12953575607)) (lf 16040911015) (lf 112159850258448)))) (node (node (node (node (lf 1597575) (lf 819744752982736926) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 123159530963008) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 140750643134532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1071986469458493610)) (node (node (lf 7379382255801213173892) (lf 15034122275) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856010252) (lf 1071953477465128968) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 119311039013001) (lf 7986683961)) (node (node (lf 114910844559501) (lf 864774696573861912) (lf 114910844559501) (lf 114910844559501)) (node (lf 29140480991253) (lf 1062963870799069198) (lf 29140480991253) (lf 29140480991253)) (lf 119311441748167) (lf 3408153)) (node (node (lf 7896026205551489900678) (lf 116561924161580) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 17181376568) (lf 106115288719513) (lf 106115288719513)) (lf 1876131) (lf 3424585))) (node (node (node (lf 4630683653) (lf 963864889196724268) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 123159664312398) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 1062968271127281752) (lf 117111747322053) (lf 117111747322053)) (lf 7449927759)) (node (node (lf 112711552835723) (lf 1008900884195016720) (lf 112711552835723) (lf 112711552835723)) (node (lf 25841409253391) (lf 1062963870396416008) (lf 25841409253391) (lf 25841409253391)) (lf 114912724033677) (lf 16376496316)) (node (node (lf 1677893637) (lf 954857689606094878) (lf 1677893637) (lf 1677893637)) (node (lf 134702591025317) (lf 91269531746326) (lf 134702591025317) (lf 134702591025317)) (lf 9076770979996205891734) (lf 3195173)) (node (node (lf 101715094462613) (lf 918844286823890990) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 15973613678) (lf 1548443) (lf 1548443)) (lf 7315693605) (lf 3195245))) (node (node (node (lf 4764803079) (lf 123157382332451) (lf 4764803079) (lf 4764803079)) (node (lf 15637880997) (lf 16510050422) (lf 15637880997) (lf 15637880997)) (node (lf 963880284776317062) (lf 7969885260326791331908) (lf 963880284776317062) (lf 963880284776317062)) (lf 16443662515)) (node (node (lf 43432789811215) (lf 954868683783012368) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384938639) (lf 108861046964236) (lf 131403384938639) (lf 131403384938639)) (lf 114912656949392) (lf 17248821441)) (node (node (lf 954862087250813060) (lf 864777995108745246) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424633159703) (lf 101166076067876) (lf 65424633159703) (lf 65424633159703)) (lf 123709622395033) (lf 3457327)) (node (node (lf 1302559) (lf 1008911881727377460) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 135256305746036) (lf 12953559213) (lf 12953559213)) (lf 7047274567) (lf 3539321))) (node (node (node (lf 1122313) (lf 123158188548160) (lf 1122313) (lf 1122313)) (node (lf 3154468875) (lf 108860778528776) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 1062963874557165638) (lf 114912455614661) (lf 114912455614661)) (lf 7986896951)) (node (node (lf 711647915559436422) (lf 918828892184477720) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 864788446912544912) (lf 90169483231246) (lf 864788446912544912) (lf 864788446912544912)) (lf 134704738771093) (lf 3211529)) (node (node (lf 118207768879251) (lf 1008901985585709100) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 14496956504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827031) (lf 3375425)) (node (node (lf 1351843) (lf 1008916279908171830) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 891813893100847160) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 734173610880778264)))) (node (node (node (node (lf 1335443) (lf 112160789782558) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 963882483865796680) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 1062958375522631750) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1639370194860933164)) (node (node (lf 11476787339) (lf 123159664312387) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 936849886690082824) (lf 130303739125901) (lf 130303739125901)) (lf 8560226109437932765320) (lf 7047159865)) (node (node (lf 7674638247921714299016) (lf 112160387219480) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 101165002326036) (lf 64324987297813) (lf 64324987297813)) (lf 122610110881943) (lf 3522841)) (node (node (lf 48929945346069) (lf 123156845674540) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 127556503011396) (lf 12416622745) (lf 12416622745)) (lf 1892515) (lf 3539279))) (node (node (node (lf 13221568645) (lf 123158389948460) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 10403020812) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289221) (lf 1071986465498316908) (lf 117111747289221) (lf 117111747289221)) (lf 16040911023)) (node (node (lf 112711552835717) (lf 7084360451406527102992) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142328850567594852390) (lf 8560262102494514708488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1062963875027697804) (lf 17248936159)) (node (node (lf 99516071190675) (lf 7895990176750040891422) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 13959872534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401673) (lf 3326245)) (node (node (lf 119307280490633) (lf 116559910125614) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 127557845188696) (lf 1466539) (lf 1466539)) (lf 15906709733) (lf 3441009))) (node (node (node (lf 4764917767) (lf 864791194952532022) (lf 4764917767) (lf 4764917767)) (node (lf 15637815433) (lf 127555161251944) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 972891881875374148) (lf 1646665) (lf 1646665)) (lf 2007157)) (node (node (lf 43432789794823) (lf 1008916277358034960) (lf 43432789794823) (lf 43432789794823)) (node (lf 8781505959783715651726) (lf 129751768203276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16309199059) (lf 3219847)) (node (node (lf 30238650343447) (lf 918844285750149150) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 11812519974) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 977398781112287384) (lf 3424565)) (node (node (lf 157234323775502) (lf 116561924227124) (lf 157234323775502) (lf 157234323775502)) (node (lf 1548461) (lf 882802295128490022) (lf 1548461) (lf 1548461)) (lf 7986798663) (lf 3383707))) (node (node (node (lf 9740205143286557491204) (lf 116561654906947) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 130851011411976) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 8560262136579375169606) (lf 128107132035271) (lf 128107132035271)) (lf 13798700558169410289718)) (node (node (lf 783713206178758790) (lf 783709903281045528) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717953587) (lf 108861181181966) (lf 7717953587) (lf 7717953587)) (lf 1098997070630109332) (lf 3244303)) (node (node (lf 100615582834823) (lf 7084369473998944649260) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 16376004724) (lf 31339772813337) (lf 31339772813337)) (lf 141302345490649) (lf 3506497)) (node (node (lf 1351717) (lf 123159530881078) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 1062950678941237304) (lf 1564847) (lf 1564847)) (lf 15638257865) (lf 819744752580083736))))) (node (node (node (node (node (lf 1138821) (lf 116558433640472) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1008916280579260480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 114362364067908) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1630363545496281130)) (node (node (lf 84122371432581) (lf 15034056739) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 828759097586679816) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 1071975472529522776) (lf 119311039013061) (lf 119311039013061)) (lf 16577650871)) (node (node (lf 149534722342920) (lf 7896017195049270280216) (lf 149534722342920) (lf 149534722342920)) (node (lf 16308936883) (lf 130851414065166) (lf 16308936883) (lf 16308936883)) (lf 48934106488855) (lf 3490065)) (node (node (lf 100615985488007) (lf 918839888643096620) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 13960151096) (lf 35737953542169) (lf 35737953542169)) (lf 140752589668560) (lf 3293509))) (node (node (node (lf 1409359877) (lf 783720904101576748) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 117661435084878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 118761215885400) (lf 1663171) (lf 1663171)) (lf 15906676909)) (node (node (lf 1140957195) (lf 1008889889078575120) (lf 1140957195) (lf 1140957195)) (node (lf 6936768500368374268044) (lf 8707745983091911983112) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1053954476615417994) (lf 17248985325)) (node (node (lf 14161191059) (lf 963853888912998424) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 17181081620) (lf 101716973740197) (lf 101716973740197)) (lf 118211661586583) (lf 3359007)) (node (node (lf 48932092846101) (lf 1008905284254859310) (lf 48932092846101) (lf 48932092846101)) (node (lf 516147) (lf 127556637229126) (lf 516147) (lf 516147)) (lf 1990819) (lf 3539287))) (node (node (node (lf 13221666949) (lf 123156980588590) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 13154607172) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172895966150788) (lf 936857586492817464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 202317522370664)) (node (node (lf 918828891447050372) (lf 7084369458605781860368) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221931) (lf 81373255860236) (lf 131403519221931) (lf 131403519221931)) (lf 183623744012302) (lf 140753999085758)) (node (node (lf 117110136316053) (lf 7896017198347805163550) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 17181098006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311441764553) (lf 3326247)) (node (node (lf 972878684850667668) (lf 7084369478396991160372) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 134155988795496) (lf 4362575925) (lf 4362575925)) (lf 15906676933) (lf 3252619))) (node (node (node (lf 13355786375) (lf 123158390030390) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279761125512) (lf 792711608869699592) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933166964745) (lf 8560262135479863541828) (lf 48933166964745) (lf 48933166964745)) (lf 16443662517)) (node (node (lf 96216999387275) (lf 123154966626320) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953460911) (lf 891809492638416908) (lf 12953460911) (lf 12953460911)) (lf 119311307530437) (lf 3350935)) (node (node (lf 30238650327047) (lf 123158993813534) (lf 30238650327047) (lf 30238650327047)) (node (lf 135802102669463) (lf 127554489745446) (lf 135802102669463) (lf 135802102669463)) (lf 1728715) (lf 3473719)) (node (node (lf 999903581552459926) (lf 1008923976355463220) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 936856485773213734) (lf 4228309039) (lf 4228309039)) (lf 15638257863) (lf 819744752043212816)))) (node (node (node (node (lf 1138823) (lf 774708756708950046) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 963875879145553984) (lf 15369347237) (lf 15369347237)) (node (lf 141300197728433) (lf 1071964475265761348) (lf 141300197728433) (lf 141300197728433)) (lf 16040943819)) (node (node (lf 110511187435657) (lf 15033024579) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865973856059428) (lf 972874285662797832) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 8707908156658962727000) (lf 119310502109321) (lf 119310502109321)) (lf 7986913337)) (node (node (lf 114908697059465) (lf 1008906382290108440) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 140749300678670) (lf 1482805) (lf 1482805)) (lf 1540279456911376406) (lf 3162391)) (node (node (lf 7895918115861830975622) (lf 954873083708637228) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 130854232637496) (lf 12416639157) (lf 12416639157)) (lf 1925349) (lf 3293511))) (node (node (node (lf 2483134469) (lf 900814494413422636) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 123159665279062) (lf 12282290311) (lf 12282290311)) (node (lf 11953940559313576148996) (lf 135253890302070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999)) (node (node (lf 3020005381) (lf 1008893187613507600) (lf 3020005381) (lf 3020005381)) (node (lf 8707709974640019669132) (lf 8560181037701221892104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130305886871749) (lf 140753864851644)) (node (node (lf 1220629) (lf 1008923974476415000) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 8781478922788425629716) (lf 134702322573477) (lf 134702322573477)) (lf 9076798002144061571270) (lf 3490079)) (node (node (lf 10330573028832560988168) (lf 864786791201767470) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 14497218648) (lf 1564861) (lf 1564861)) (lf 7047258181) (lf 3309923))) (node (node (node (lf 1006706695) (lf 864790095440904244) (lf 1006706695) (lf 1006706695)) (node (lf 11879620745) (lf 15570526312) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821732469624815622) (lf 1098992670636671032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986913395)) (node (node (lf 43431850270731) (lf 7379562399781945344016) (lf 43431850270731) (lf 43431850270731)) (node (lf 96218744414351) (lf 11812306956) (lf 96218744414351) (lf 96218744414351)) (lf 114912724066449) (lf 2105569)) (node (node (lf 954862087250813074) (lf 954863187164315678) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424633258023) (lf 936857584211116054) (lf 65424633258023) (lf 65424633258023)) (lf 123709622493385) (lf 3506477)) (node (node (lf 1269907) (lf 7379562419573154644020) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 17181802604) (lf 499765) (lf 499765)) (lf 15369543845) (lf 3424633))) (node (node (node (lf 11208417415) (lf 116561117995072) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 11812274184) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1153049061109858372) (lf 57729259970569) (lf 57729259970569)) (lf 134705544077493)) (node (node (lf 96217938911371) (lf 918821195602968600) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686289) (lf 81373390077966) (lf 11879686289) (lf 11879686289)) (lf 134704470319253) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 123159530684446) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 13154779204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321431) (lf 3440955)) (node (node (lf 319523) (lf 918844287360761910) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 1098992669428711462) (lf 12953575599) (lf 12953575599)) (lf 16577781959) (lf 123156242235408)))) (node (node (node (node (lf 1204363) (lf 864780749256523806) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 1008923977160769600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 114362498285638) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1941613)) (node (node (lf 9597722763) (lf 15034122307) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 1098975075229401096) (lf 97318390292645) (lf 97318390292645)) (lf 128107132035209) (lf 7852597337)) (node (node (lf 114910844559497) (lf 7896071238244798824472) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 1071971070053826574) (lf 64324987412517) (lf 64324987412517)) (lf 135804250415315) (lf 3424537)) (node (node (lf 1253401) (lf 963882481986748460) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 108864805060676) (lf 12416639129) (lf 12416639129)) (lf 1925351) (lf 3457353))) (node (node (node (lf 4630814725) (lf 123156845396003) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 123159665344598) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 1071975470382039128) (lf 112713432342661) (lf 112713432342661)) (lf 7449927727)) (node (node (lf 95117487743109) (lf 918829991159250960) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810471) (lf 1071971069651173384) (lf 61026049810471) (lf 61026049810471)) (lf 130306155323533) (lf 17249001711)) (node (node (lf 3556974613) (lf 1008900885134540830) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 11812388886) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002144061472918) (lf 3227941)) (node (node (lf 101715094462601) (lf 1008916279371300910) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 16376266868) (lf 1564851) (lf 1564851)) (lf 7852564549) (lf 3244397))) (node (node (node (lf 1543626759) (lf 123157383241780) (lf 1543626759) (lf 1543626759)) (node (lf 15637717129) (lf 2097307) (lf 15637717129) (lf 15637717129)) (node (lf 1035937878814244998) (lf 8560181070686570725444) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577880275)) (node (node (lf 43433863553039) (lf 7896071233846752313360) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 13959790604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 123159329734800) (lf 3162371)) (node (node (lf 1237015) (lf 954868684722536478) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 13959987236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1008925627905638600) (lf 3506479)) (node (node (lf 1288063580368977934) (lf 918844287226544180) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581245) (lf 17181868148) (lf 1581245) (lf 1581245)) (lf 7047274535) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 123158187761728) (lf 40133852274697) (lf 40133852274697)) (node (lf 7181033515) (lf 13959757832) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 1071971073811923014) (lf 119310502125765) (lf 119310502125765)) (lf 7986798679)) (node (node (lf 783705509597364358) (lf 774702704026288152) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 91268994875406) (lf 1466419) (lf 1466419)) (lf 134704470204565) (lf 3260681)) (node (node (lf 87421443301511) (lf 7084360466799689891884) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 15570698344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14967038111) (lf 3408193)) (node (node (lf 1368227) (lf 116561924243510) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 114361558761528) (lf 12819292319) (lf 12819292319)) (lf 860263) (lf 774708756306296856)))) (node (node (node (node (lf 1597587) (lf 123155905798174) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 123158994157640) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 1071965574777389126) (lf 565315) (lf 565315)) (lf 15906726093)) (node (node (lf 13624270987) (lf 123159665205334) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 7305793433487435923464) (lf 97318390243469) (lf 97318390243469)) (lf 8560262138234951729288) (lf 1693418338862825528)) (node (node (lf 936845489248239752) (lf 116561923997720) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 108861583835156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 135804250415303) (lf 3375389)) (node (node (lf 31337759301641) (lf 123159530799148) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 135253084520516) (lf 12953526425) (lf 12953526425)) (lf 1990891) (lf 3359063))) (node (node (node (lf 10000375941) (lf 810743601377476654) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 10403037198) (lf 11208532105) (lf 11208532105)) (node (lf 8412670172896167502018) (lf 140753327489132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407344877742)) (node (node (lf 774698310208405636) (lf 7379508356586416799760) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142328842320922066958) (lf 8707836055084459556872) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1062962225558880396) (lf 17248936127)) (node (node (lf 117108257235091) (lf 1008901984646184990) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 118757322850326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 48934106505241) (lf 3162407)) (node (node (lf 119309428007061) (lf 963865983540903982) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 130856380121176) (lf 1466523) (lf 1466523)) (lf 16443580645) (lf 3457393))) (node (node (node (lf 4765048839) (lf 864791188510081078) (lf 4765048839) (lf 4765048839)) (node (lf 15637880969) (lf 1044943975603830854) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964805) (lf 1062963874422947908) (lf 48933166964805) (lf 48933166964805)) (lf 7852679221)) (node (node (lf 43433863536647) (lf 112159850348560) (lf 43433863536647) (lf 43433863536647)) (node (lf 8781505959783715618958) (lf 134149814779916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14295916691) (lf 3227907)) (node (node (lf 47830836387863) (lf 954873082769113118) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 101166210285606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1008925627905540248) (lf 3506485)) (node (node (lf 1288063580368977934) (lf 963882482523619380) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564735) (lf 891809494383247398) (lf 1564735) (lf 1564735)) (lf 7986798631) (lf 734173610343907344))) (node (node (node (lf 9740205143287027277830) (lf 963880277192015939) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452171) (lf 135249057988616) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 8707836089169320017990) (lf 114912455614601) (lf 114912455614601)) (lf 16577880279)) (node (node (lf 1187857) (lf 1008901984243531800) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 13959806990) (lf 3691405331) (lf 3691405331)) (lf 1098995421161226388) (lf 3375377)) (node (node (lf 118207768879239) (lf 7379517379178834346028) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 16510222454) (lf 3825655861) (lf 3825655861)) (lf 141302345490641) (lf 3522881)) (node (node (lf 55528894341157) (lf 1008923976489680950) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564831) (lf 1071957878195994680) (lf 1564831) (lf 1564831)) (lf 15638241481) (lf 864780748853870616))))))
set_option maxRecDepth 524288 in
private def p24378 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa0a085c097021603da6b6c1ef00a602062ef8d6c80ff1824316400180fe00040404dbb88f21802218c41f005610c26d9c6090c7d356e2118db28f0b356c3c24db983de177c1aa82269b67011c6d94db783de17841134db587fe15e43644db3891a11122eec4210bba14142274db187fe15e40f342a3800a00542e584f108890a661518299078514de3cf878c8a3b1ea43a245198a3a14642b645358a6a158c29b4d0b80e6342a6d7c5491b5b136c2994dab8b9613c42474cb1884632c26a1c07d0df31ea437c43758bde019c22c437386e60edc1ba47c783da350a37ec7c70df936a629084589b4f0024002818c9b4b00140c74d639ac601f2229c42508a5368e0368456868f08440a48343868e0ec41a14da18ade160a6cfc51f08a5367624485c10c0106561fc86c88323065400881909b37048c0a54d998a9e160a6cbc585092a161a6cac3af0d9e1b2a3a6c7c10e99364e13782c09b23173c10d44ed89da15b26c7c097017d36360c18129068a0e8211cc3f707f608e26c5c5710b0536261fa836c9b0f048c0c74d8586f62462102c1ed005e0a2c1024d83812e03ca6c0c6510ce1331e0e68cc70ad935fe2bb81929afb03dc13d8097055d35ee17683d507e610626bcc2ed08311d963e887649aef15cc2c14d75812e03026b9c4dd0cb535c604b80f49adf07e413d80209adb0d341134d6b802616a26b4c6f500f5359e210805f089d08262dc82090cc61ce43e2c7b90f8935960fb85ed0b51358e39f86f29ac304ac28c84e49abf094c1534d5d80f61cd639a8d5b8fb21bd26acc4e70ad91e2e3c587d70de5355e2fa82649aab1a2c5bf448f8846123c01e84449aa712343004d518f9a1a823e7c3e3080d1ba637487ce885f107c2174ac9805e00dc5644d4f8fae1e2a6a6c1ed0409352e03180949a93178c3004d47873e052a6a2c6530ad9350e18c85b10066081a6a0c279013a03ca69fc66d0d6134f6091814c9a7705ec2bb81ea819315e41ff86ca818b031400380c8996b0fdc65a4d398aea1a1c3644d3787d205740ed4d3587d603840ee4d338cd219942d441e7839a079a698c3f30ae21b4c36485e907ae1acc30481549a5f15c43698d2987e61b2a68ac511083b1e8439541558d621acc32885c50b51053e0a7800902a9106e20e83af08352d9602384408dbb1bd436dc0030dba1b6a5b1c60f094d2cd604d84ad0185116e038845a8e2f1f4438b445b884a14b42f7845a86d70ff436640fb80a2014c02a804f009a03ec57e8b3b16e22d841648247174e0dac2f88bab0d26090c5c2436b848e2e9c0fb824304722e141b5869317552bc62d8820481f703fc0288053009e01342128b6314822bc459a8b37059217cc07d845b19f215dc1fb81e696c7014c027804d16ca2dcc57f8b630592091c67c824317620dac5c3869317712d9607f8053009e01346948b650be634541218d311a5e091c6998b029a6317cc1218d15059234c4699cb010d3a2bea68ac4251a2934a62128b5d0be634a2698c2c9048e2c0a697ccf90be6109407d818b08b51b1e1fc86c69a5b147c22c4d2b86160f0a68cc30306dd2d9e14282f496cb013422a8b6716c91156212845496cf013468c8b67084a34b422d85ef1a5534b60268d1916ce14b4695c69116d134a668c8d1108b62ddc23d852d16ea1a445bf4d2789b615b2692c4791a2d348e25984d49a4309e41534d1f8b9e012422147878f521e1a68ec7d90e69346e328868888ab148423d84549a3311f468bc5e71a213456290847b08b11cf6022833b02a11b9e373873c814707440514d13884a1152688c42508ad343e2f982d89a1710946854d0d847217b42f886cc9a1717cc22b4d0983ee08e2683c1290319341626685829a0709e417182dc9a0304fc0a2802099ff09e416e4cfd884a116a67dc4250be6116a67cc1f70be608e267bc4db09fd1e663ee87988e1b1ee438647b78f8e1eda3cfc7d90f091e6e3ee879e8dd71bac3cd474b8fb61d2a67accf50a251e963d587a48f431ba43d04cf58f4a1eac3b44cf38f0e1ea439d4cf1839a074407a4ce385ce338a677c4ab0ad933b613c82d899d71794300462984f218a410782a88d371a6c34b869917111a6e5c5869b177933a65c88bc10d3a2f1a673c3c303fa0bdc1904ce58c921efe37587be99c70e7c2094c9d87363272670c377077a0b8266fc1f903f60f0a66ec2790559336e056810499b312942b64cd787ba18ac35a4cd58d1a1a2c5de4cd387c232da668c7770e431f6c3904ccf819633363be8707820a1bb6376870699970e845b64cc984160f6415341e981e207a2663c12b03cd33161918cc38eee1d6e3ed875a9983109c214856c997f0be41914cbd81aa329265dc27907b20f0a378c6f10f3e144265cc67b0ea310143ba86f10ea21d8416083ab06b532de17c835a996b07340bc81e6996716fc3004cb18b961112583c7330e7f1f5c39f47ad81c218e458340f981f2003c07d477f8eea1012377c6ef0efd1b6636c87ad0b151d563e08754995f1f743a84cad82460082655c1cd03d132a626d84fc994f08441334ca587ca1024651c1dd19431dd4393c7dd0e4d1cbe3d5872e993f0e6464ec3d30825326e1ec82a8881b041439087db0e01102e2cf8597039a079c0bd81790d110e8e20683a30815326631c864a992f0e0464ac3e10815324e30a83c10ad9) (q (ReplayFast.packedGroup 6 0xb6275dc3f90d113ae61fe86ca9d6f0f242024eb58ae21b3c2c34eb385ba090c17045838ade15342c14eb18ade1612757c3d707e61b4420c4ce387de338a756c18106e13aae2b885848ebb1d741904ea987e63a9e36884169d4b1b443584c0197fa1a9c6004c9d87de3272751c6d50d653a860938dcf8cae13923abc6d31b9d1cbe160872f0ead3a7e1d583209d3b0b9c20c4e5187ae1b447284c9d85d6327274dc26f05253a660ab808d03853a5e2e286710b3e18b274ac67b06b53a4e371876e9d23134471f4e8f8726104a738c3dd0ae21b3c1fc86b30d921b2c3108e709d1b02dc05880209d170bbc10582609d13159425e4e878b8e1112742c67b0ee53a0e117836c9d031b3c3584e7f8ae239f636785849cf7055c0e24e79843a0d620efc3e902d219ec0ef835b1cef1d943954e758d9e1aca739c3fd05ad39c62f481549cdf07441e144df89be04b2736c63905811f5637787d49cd7082c7338e698d4e0aa2733c20b067d39963df864a8a63136c2984e638ade15342c24e61828e0d0272fc06b0041397605d82ac9cb715cc65a4e5987ae3942724c3fb1c91395e2f784529cab0d141de82a89ca71b4c20c4e5185d6393e1f784189c9b13a42b64e4b82c60d6a721c56f1c85392607687c09c8f15442c24e45873e0bcc20d4e438a8a1612720c5ef08ad38fe253856c9c7b08ac16b4e3b80e2344a71cc3ed072a105a71bc1051c6b1c14396478b80a6119c2f0807d0f16113a656c069195938ce2f082249bb719c41818dda8e7b13d439e400180fa03ec0004e318ea60b02717c2c10eaa1db2716c5710d9138ae03684829b9b16646e64e1f804e11b421745cf8b9e387a714c735040d389e32a830c9c4b010c22046118c220a0a711c02b00f9375e2cf858f0ce10cce012804f1bad0546091833302a1388629084770f71387e02484448a2b146c28a856c8e1b1c341034e1d8592042a70dc5c109121eba670c04719c11ebe02187ae9a4b01cc6924e158636385270cc0711a2d385e2dd842e9c1b179c7064e158b72081a709c4a30c29384618183709c1f01a46be470d8e1a04ea706c47d1b45382e08880f69c1306e46a54c9f87da327a01ac0350632081a703c05b0696089a702c58109b1380e1ec8cdc9c0302ec2604ca9828e32a26ffc5630b0537f668e837f040d37ee1a482269b8f3474103473980ce371a386c70d0e71374e166810a9b0f1bd43798d1d0e7e081c6a68225044e0f3418a826f07ce1b843b1835a8f1f014c6ea460d8bc2017c39f878f04490ac609182b11b0d017602e8dd281330a7430680989bf31d343b64df786060cf26fac30b1ae537ce14085a8888f13dc223409981320a0a6f8c5e31b6537ae1fc83c286c30d840c94dc180b637026e5c5eb19f936361ff8d318af232aa697c163089d343601e85c1088533a62b384ba83cb15e40f24ce189ee32c2669c0671a25028e25280a295e30fd467047dd877a0dda3edc6e30e891f5e2eb82248a3b14746db47d18b8e110a3e4c3f70f8315cc65547b98be611623d9c1231b1908260f682088f6307dc686469b8d3633a23d7c4231bd51eae02f8dca8f5307b457847819a6234ba101c1ed040508060f68200840f07b4103442d883e10b2219c41f08651dce1bd8cd2845307bc114422183de0882227c421089d08960f78224844707bc11141e987f607a2314c2e30c511cc63c087308e3b1e0438e47098f021c2238dc7ab0e351b963b986e48df71dcc37d46e38f521b8a3cbc7c10f2d1c163e087048f2b1f443ca475d8fa21d72370c7db0dc11d863ee87608ee31ee43e446d78fae1b5a303c7b30c0d162e3d8858a8edf1ebc2c543ad8ede0eb23b6c77107591b863b683ac80071b8400146df8dbe000a36bc6d700051b8e37180028dcb1b940014def8bd6114a6f6c5451b4136de02f8db69b4710946d1423983ee08e26c8c1f51b2108162da82049ac310a46b04d958ae23652564c033159134ee0e68d3a96c7109c5b14b6588462d9222ac07108a904b60e7812c850707e414144a7884e129a10dc1f5043511062118440888f108c2234459884a1162186c1fb0619139621484e483cb07340f241eb839a07aa0f1c1cd03c5110e2118442887f108c21f47d98bde1f6214dc1f9053534e61fc8d3899f301cc67c4d1f8846347a6f5c4b5088537a61de83b906dd379e26d852e9bcb05c401042b181ca0082155c2ab07660ac26f1c14b002e02fa28fc067090717ac68843758906109428f83749b7f171c6df47478ee61d1a6cfc5ef1b3d378666884029ba710846e94ddf8be20d9468d4cfb80e633ea6eec1ef05720892113c1ef044d37060f785d71b810a6e306829a9bb70f6c1e14dd98bd236ca6ebc10100f5375601381a500f9374e283844e9b7b14ac6de448180e212023ecc42500e214b422c4457884a019c22b47b58dea1f643da4dd189e215726adc5c11ab5373e2b885869ab713cc6ad476b8fba1dac1d64d538b82354a6ddc5e71b7537362cf863e9b970d2c6db41bd837a00ec04a4dc987e6327a6e3c4250bce121422b4445884611126e2c58f0c7d370e1d982d68e1f1f5c3874dc18696089a6dfc423008636fa040c1ef010136a632c83c28903179c21284811b511e3e15980f68a3b14743c74dbf8972110a6ddc5c11b7536f6292856c9a5b10942f284811a590a6e162829b013a) (ReplayFast.packedGroup 6 0x80e10187370c3909de13b8633058134c61e58d31200a401e4dd8e6d12cd40161e58cd70cda270c801c96f1cdb034c6524d319f160f2c204877b0e0a1ddc3908775195e082c6988e6d03a604bc516866d068539b61e584091376082c3bd87bf0e0a065c07f8a2909ae035c31c8c99020e2d5c32485fb1de134c61ec83ff19ae18ac3368e6d055e029469880cb020939b61ff826d1a62032c5198e6d138540061158f469fff050c19e4ffd8796100a7ebc0ff1fad3fee3398f689ff306ec0f34ff78bf619327fac27f07853fce2b384be9fe307f41a14fef84fa0f0a6f2c1771bc93fb61ff80cb1a613fae22584c69fd3055c6d74fe781f22be27f2cca103b50ade1d582b706b13f8e0e7830519753eb60788fac842b08540a183429fc303545084fdf81a60fac0ee4fdd80d603da7edc74d0e493f6620483830eea1c9c7c94fd781f23e0c57d4fd5819607927e9ccab012e3dfa7e8c57919693f3e655809d1efd3f3600f818e9f2725447c981dc9f970e341c1890e9f930ef416c4fc7994210227e2c3e5071a3c8c7a44fc3926e3e3c4ce4fc187c60f9449f4fbf871a23fa587c2f5161d3ef62528f7e9f771ec40358d309f7324fc31c896a9b8b16346e24fb782c606b27dac38312a13ece39f82229f6324bc0b488f09f5f0ef41d9833e9f5b03bc0104fab8b2a164c1de83b304fe0d0419f8045027a00827d4c1e7198e064a7d3c90f13fe057c4a84fa5860e196a7d1c839107a16a27d0c1ad0efb1c6c3be4f9f897e121c25e4f9d860a00827cdc3d91976337c18385a89f330ff4698472f9a6a0fac3974f658d0a3d927cbc4a3094a0a0a7cac3fd0d0a1a046f9ccdf1be60f0a7c9c9fb01aa25427c8c3e507c225427c5c3e31f153e3e1f28f5699a333441d14f8d9b5e285a7c5c3e1135533fe1fe8cfe9f130c1c1e14b018d222c023dbc5910b1a1a2239bc7b70e6d383e0f38e0f19553e1e1e18cdf04fa16a27c2c0f91f093db61ec8f6c9f0b2be47c1cf831382035449f4f8381a6035c4b54f819e4634da7bfc1e7195601a407b4f7d802e064a583cb07040d3dee38e87a69863135c6184f7982ae0d6a7bbc2f517013dd604e82829ee736d479980c89ee310d42a985009edf135c5dd4f6d85520c9c1e14f6b8c5e3da62bc83ff0d993d9e31e85a89ecb1a042d44f6384fa384a7b0c36703cd3d7e1038b07044d3d7631786489eb7034c0ae81d69eb318ec7094f5781aa07727aac3f707853d4e0b481da9e7f18bc15e479d83fa0a42384c7090f393cbe7aa8f569a1f3cbc6874efd80a63bf277fc4671dfd3bc60178ef09def16e479f4ead87f23ab2763c5431d8d399e0138ef680030094000478f87b2399a1b0c4710f1d04a609483609d530b8c7a94e1d80d63872719c05f1c653a8e1eb8ea89c4301c47104d9f884a367a198c3f10f8107a60e681e8824b0cc409244478b96111a686c3d71d451ee62488d0c80e701cc3dc4d91809236427abc579019236d465a85e90d113d561f882949ea70ff431e822d19d93d462b98e469e9f347c6df82a69e9b0f6c0a3866d068136261158d88832b15c40ca4d159a2a076a7a5c3b9075e0bbc1544f4982be076a178c2f1083138f61fa8e3c9e8f05e41fb836c9e8b0ef41d8820b0551397e16c82dd012e397a2e2c62b0d6512be257856c86bf17146b2435d86be0e9c1ae42398472079a765cecb0a1d04960928e268faf014c3eb4447808e111a70bc0371c2d3d0e2a1854114493cbe0368f2e9e8328f40808a3e9e7f0c741034f138b8e3c4a528c06901f90a965218a51007e0a92679c5bb006e33ca783c0370b7635326b5c0151ad533ce2178cf31a99350e2448f068e1f00d40d18d430e7500d62dd803482df1ccc387816e9e7b2c1c3d44f3b8b5e10ba79cc4751e0d0a960e882a49e6f17b46d94f3599e20b82152c2a5017d3c7e0e781d11e3d3cce2f4863e9e631e146ea4f2f822233c219dc4f706751c362dc831d0e193cb6056882e8e6b1cd43e34f118b963c42795cb071a9935766ae8d4c9e5315542a684529ac7358c3eb4f27800a03f2792cd351e4732842034f218e9a1dea3c5c1a10a0e1e2a78fc5930b2a0082780c5c7007a122c7804f1d8b42164c267862c9e37073c0e88423007a008278cc39d04c13c462438f109e2f1794366421b808a086a687c3c1077607440e680fd1a1e368a78ac6f500f13c362e38f0c9e27121c2598f1189e210fa787c0471b353c36259807e9e170154227433b8676054a6b2c6091ac93c262118425093d3c1e2e38f009e0b165c3164f038b8e121c780c4b308853bfe02a8efd835201f277dc5bd09261802778cef104093be623d84829def01440cc80789deb2c1c1024ef3949211845274ef18e761be40004eef8bc63672776c3cb1dd70f942034ee982be076269fc3db1a7d3b9e115839704d13b962e385c509f13b8e1f083571dc3101c76fc7650ef13b76307856c9db707e40fb82d69db306140c480209daf14d429c84db0ac1086e19d821a9dab199c33585a89da70fdc2bb818b03cd3b462cc858d0ce13b3e250849b0bce33f2766c3f702f2078a765c4c70dd61e8a14ac57702f6079a148c295074a0a42764c4d909813b1e29e892e9d8b182c2534ec384560dda16fc3c91d35086e2e6821a85b70b7c1dc82da9d8308ac1b94ead8d0e3ab275fc3890706272275ec22b1bd2))) (q (ReplayFast.packedGroup 6 0x2dbc2308e16a09f03fc825820905ea1db48268acf04a62d4c187825f16ee16c401782070e761e1c336866b0bf63cec5b7803d088a122c5b9504d841203fc82582f501fe3e142bc83ff1fa5412e1cc876ca09315e47bf4611815a266204ec09d0c21411e567841115c50b1e16390369aaf07f46ab50458d66187c3ce504382ae3f52820c8ff0a82271281ec9190a82285a725c67b1c9540ee26d84ff09fa151c6df503989c615b281bc3c90811405e10e836c9e7f087479f50058e563fc638b81ac9f0b03fc7c24fdb867a17341a04f5586063d52397c26f0e5d3efe19f83c303fa09b41474e358c722672707ce3502051db61ed8fdb206e3efc80283d1015a09bc7f88e0f05ee1ad430b82930e9a405c1f1876ca00b40dc8024fbfa06e082407f89b304060bd47df8b6ca06f1b441ed8fdb0d613f660a18fd8a05f24fc7ab89c0831b01a40c64ff187a21c7c3a481d31fe20a32707c3d1067e0d040fe812f1c1e074a7f8c12f1fe1405e17b83030ed60f9c4f64fdb9d46082407f866d05ea40d450a8fdb16d9401607f820905ea262c101901711f13f6e1c6892c9b07360c7cdc0051b1d3de63448f689eb715dc0c581ea8e5f18e43974f1787d61c9c0ee470b9f06041209dc70b027539ae1818eac8dbb1b7403e4e0f9fb60a326bac0ad126d340e0ab81ac99770e3440647b38bc63c5a176c0d70209082680286210c4e383c66b80ff04120b8c521903b05da0ff47548cbb1f360ca4214842309fd0bb61ec827904160b8c153878f068e0edc1838d75018239ac6814209a072383c66b80ff05da40dc10583d9207608241bc838f07463e2c3ba89f90e4e26ec4918f5b12ce07341ff8579195640940f387b30326136c2b6809f1efd082681c83cb1c1e335c81b820b050a0c3c3c7834305ee0edc181812f1f1610243ba87770e4e1d8439089f903a640bc49180ab07022e445aa82090af2193c7bc81e6a077383c66b8a2ca0730bb47079038a00b383c1ec86b49c1f383c353862b01fe3dba707c3d9041640c481e80ff2076383c802501987f20c0c3358ed51eca4062707c3ff1c1d40fe3208b8ea07b19b4516503b8cda0bb450a503785da080c81b903999ae283281bc2ed206b080c819c66d1429383e2bc8e0ea06309e417182a8a05f248c69b896680cb018403282d6a05b135c5b9432f877a0cbc154479d9b6a03242bc85e90f3939ae16b801b1ac90bb61ec82ed073239ac2094bfd97fe2ff45fdc64117f539ae1cc82ed07b20edc1dc8e6b083540ae1f884168d5f0f6433586270d5d40a630b8ce4a04f0c0c1b6502583ce01a46554b5d96ba2be415c8b7aa047018c0c64d419a82360c15650218072025280fc5fb0c95407618283c2a037018c0c94c37870a246261acc371866190461a4cf380ee33ca80cc23106dd405e1c68b6c98630ff4618501580ee150c0d850138bf601f2804c15d166d3eee2bc83ff1f753f761e584089f571a1c3664f358eea0e8a790c6930c9537866f081d29ac718f41b54c318c7a18ec7cd432d874610241c183c913050b7e7ab80d51c6d0b3e2fd86a4858f3c8416f420384060cb4167839106060f6c1fa8a571702337c1e182c7058a0a046c486c717a62c2c22d8685175a05542618890859f080c1c8832d1fba03fc181839107ea08ac6c4836f02fa1ae435b82cf07823cd2167c68507960c0c1c883db059e0fd466f83c3050230c4390877708120f944128f951daa3eaa618c3cb07b6358c6188340859f0fd40e681791e8e0f0c16781e49fbb0c0c13c83db05c639aa196c20301fe402417a8fdd1f820e441818f4d079610243ba8727065a28b27eec3f907220c0c1ed80ff039a05e47a383c303ca02747ee500987220c0c7a690091f820f2c20487750e4e270c7ef896ea0130fe41ed8391060607340bc8f470af2337c1e183710be209f43c78c3199823b523ceccc102a9080e1ce82028c6702b4567432d87b60cb435a866d14663d5c4b7432d9f8602b45678215896e2dca101c79d065a1e7410a8b9504060cb6319832d1e9a4022302c21106790cb61e5832d0c3e18943028c309fb308441a14605860a0c1c1df83bd03f615e466085a90c7a08b47b486050bca022c653432d877e0cb4618cf911fb1080e1018b6c865b0c141de83db0d6a3d641978c3084070e8c3bb87210796358c3ba83db04060cb43538340865b0e8c3bb87210796358c3ba819704061a9c19683429ac704bc0a39012865b0acc196824f0476094458e8b5f14e22e2c02980270bf6358a302c3fd0af233042d48fad0c7a0b82101c3cb07b60ff452286b50cda27f41f0820307860b1c302833d025e404e0e99011815a267a302c251171a2e3c3208b8a84070f6c35a830f05ee0cbc5c68b550ed618142da8289040530c61ed83fd19be15e46608ed50c7a08b47b482e10bca3eb40458266842b1e7410a83d90b8a0b8c07f8c30a01f03fc6984f458c42189c2d44d3189ae2e1a10ac27907b203fc1718ea9199239ac7a281fb060e18ac31086a70c4e16a410a801b01811e76698879ca0130e0c4fe479d873a3e2c1e584090eee1c843a5879d1f160f2c2048775201e0e0c4c1826f201227f2807c0ff201b0bd45b6479d87b625d405681d3138604bc33686b50686185c3ce5009a0121daa805c66d1ee1402617b8f4c9a630e7469847378cf628ba319c38313f1) (q (ReplayFast.packedGroup 6 0x32c20487750eee32bc3af4375815a338c07f82f50e0e26cc6fc8d8d019639bc7c5839706ea23fa737c0ad07a2333438d4df993660e245b64707815a338c07f82f50e0e36340658df907c60f9c4f6839712320dd6567813706e937e613780ad1b1e1c040824d8f815a327a383c26f015a0f4467180ff05ea363c1f183e713da2db41c5891902f20794065840d881a074c18c828d0e0e1d3a6f1ca070aa60722206c0ad0819363e13780ad16da363c189c0ad07a20c4c0e94d8f84de0c426bfc1791faa04126bac3f71eb50c4e18c83131bf20a32188c3cd062135ae7f6810499c70f5c36881cd07e2337c822904707e20f5c7534cc38c2e1aca64fc3d10e421d2c37081d3062b0c5414642d1845638f416d83bd05a11f6e02f87db1c65294e5298e3c986f07640ab8ec11b121adc7e44b7d9a6a2672583c3e90ec21c9c1ab81d7043a032c16b4a53877a36223afc26f07c60aec370821d05ee3d1a3a6c38913151c6e1c484068c230df41c389ec8b6f2b4458e856b807e378a280c3091b110b4e16682f4813b0b4c04e437586ea2c6a26fc54103590c4638f87250ed61d341d5831105190e6629d81ac86eb00fc6c7432b8ce639e2193c71b0ebd0b0e18483c2857f02f405a80211a020c240b984de854b0ea414642559eae278a109c2c307520afa104cee10ee5080e1f0840683d30fa47a9406182d20d6c73b81da8083100c66183208037006400580c0802b006c1c7825500360fd418183db00c23624115836f040600540f4833f042609440208a4514a61a6452740418d7201020f4c30307b6199c33586a70d721a1c34286b7008207342b481cf0ad6063c6498d6a808333047ca401584aa006c64f806101fe08241ed830307ea01040f486b30d62187c00a8a45147a0a9465d838d1012406200ac3db03d21ac4359861f0406095400d83031b1201841fa8cdf07860b1480c8d8d1a7200547e642038412095400d8c9f07ea0c0c115836f00c203fc1ed804114862db456782a5064e0cfc1098202864f0c0c1ed866b040732ec7ca41e987b6095400d83f501fe082418180410655018607f820904aa0f6c00d830307ea01046718d891ffe080c0be817310f221d41528021147a3fd2020c3271cdd006e12a806107f60f6c0e682b304120c3c00d80410af236340f481e7065633041ba84130a020a941d1877b0f7e0e6435a86170c4a187c2db8b7d16e6193425586971f5214645ba45b787f6073466f82c5059a0f0c7c48f69060a16a4341819287330824336901086eb01840e6857904aa33041ed83fb19be01040f38d8d01de07a41018171004240d450a839d068d0cae10480ff0c2212e2020c06107b609543688c368037095403083fb07b6073466f820901fe031400d83990b6e104c2bc8d8d03d2079c6c78009008200fc0c9837506561ad41a286250c3e0c1c2d48d71160d0cae1fd83db039a337c333866b065635c46f98b078d063da21bacd8d1b1e010401c83db07f6073466f80c5208a006c5b68375058a0b2416686a71c26099c7b485e51da916de1cc80ff041201846c690351b1e0e742db439981fe0824062825500c20fec1ed81cd19be1b44822437587f607341ba85b7078602fc6c78305001e32ac6bf81e280c30824030830f04aa0acc8328399082614046ba82a507ca3ff43ba8727015a08247e1450195a22b3c126824304b609645658acd15b62c1c53044b989ae2b5a152c0ad131508564ad891902ba27b2030c0a5073241941ed8255041203fc062801b082640cc35a86170c4a187c25b84b907fa419c10a824d04b641a41e58f911fba1dd43bb87270e960a9466f8f931f864184149826d1f120f0c6b883291d6640ec28080610abd0a961df82a50689085607f8209018a0f6c81982150d6941a61cc9062a0cf0ff400d8375148a16dc7c48cdf1b1e35c42d4822d05c140ce052866d20663e447ee87750e4e41847c95033873240ca832c2090736080c4c5905f92b627b4056905ea0c7256c82f89ec87370e6c7515061a0c225ba7b3c3c9051d35c631d8f668edb0e743b640619ae201b4030849c9e431efc79042d985ba0b640358d708187003c00280c2a0c338dc519401b8036003405f4e6f86ea39bc05f4fff84223ffa82ec3db0cda1ad27cdcf9b1ae1415682a8104986f36341fd8c370831411e07f80c50c22411a61bc2cd0191104e61b905c87330e642094c9f85ce327a583c7d70b6200a45834fcb925a150c5114c379f9630da82fce371421104e12a83fd07a60b9c209505d9f9627b282dc6051ea628d282cc16302ba25c282bc59f0b2e1a2282ac6ff20a71e6426450518a8e136c827c43509f50b4635b82d0a09b07e40fb82d89db703d476d42d185a20dba825c4db0a8e10d427c4e3781aa38dc3025001830e060c0104d55877a0b723b6c303200118161f48f568b6f00fc020834286eb0ef413f80bf064f00fc302425584121db418780ff07b6412c17a904d159e18441ba8a6f0202009457c8b73209e1ac435a8b7d0c3e12cc5b785b71eea09545a982070e761e1c219425594860c9c12a83c316ee1aec6aa504f841241343b680ff20960bd456783350cda2d4c5c086a716f20a2c4cf4375841241343b680ff20960bd456783db061e094c12f8b5316ee00bc2d882070e761e1c82786b516fa1a2c34b8b7f16ea0dd45b88b731e02) (ReplayFast.packedGroup 6 0x55c19181ad0d1a1dca078c98b071220e441e822b054a05e41cb8f4703d63b0418480ef01e219cc7d68d010116072429d85530d4617ec4c842a593160e2447c81e71da604dc0ab84df13410a4e30b864885130f5c368837484e302b41e8874d06220a2414983fd20be3e4419687750eee1dec39387210e0a074c09782a5070638dc83082f91b1e04cc09c813703e209c42068351096e416c0ed85491cf512de3b080ad07a2208c4b581050e0e034477183590db619ec388816c881b23c43028928854b02b47c88e7885270a2405683d10e9a0c44159801507f60a4c20682a510aa27341f0838308121dd43bb877b0ec21e6c390870503a6278c08281090196033c01381e51a76055c4f3867b0a260d6c1ae82ff096d0a9605682a51ad512de21087da881b104c25b435382f636ba1a8c07502110a4e18883fb051202b41e8874d0566005407f89d510e621dc4f6837f142210342db870107520d441a9871f03a604cc09c8293019601640678d3b0db61f6c50b87410a2608943d185d70c6a3992149c0ad020a1c24149471f815a1c943828d6a8e030fec2db801513aa0be443b8873015a0f44159870103a604cc09c87070dfe1eec082810900b2033c36d8741044a1f5c31a864a8e0f08741e882b30f321dac13682710fb613143ae84c68e0300544ea837f05f21c7c39287610e0a041406581e51a76055c74a8a168b6f065c00a89d506fe21dc43980ad07a216dc1d4876703a604cc09c87010dfe1d243e5810502120a3406580d1019e0c7469d86db142e1bd433d807d0e0717ec34f4701815a1d9c1e881d3002a27541bf87990ec21c1c149c0ad07a2041426487010e0618bc3a586e91ed20a341498673063a190434f4767802a27541bf871f0e4a1d8438281050e0f032c0f28d3b02ae285c33d835c8b6f065c00a89d506fe15e417c887710e602b41e885b703a6285409981390e0e1d8c3b38769193e1c143d28271020a0424065804f03ca34ec36d8157142e1bd433d85110a7a01f2383c35706b2055c339867b1f1916de38f87250ec21c141ab9043020910364ea89ed06fe0e842db42898e0e02b400a840d1cee0c443a6828904561c1c2068cc3072e0fd41e88ccf07ca10243ba87770e4e363c13681dd03b6032c0ab82e10d6e3b02667c74d01fe0d2405683d106220acc40f88231b060e8c5688b5f0eee1c847cd896b03a62bec06880cf026604e436d87410441330e05680151cee02b41e88e6f07461ddc39081d3026e23c465280d5125110363a68707015a0f4400a895b13aa330c1cb8ccf142238d416f83a90819333e07f8ad11c6a3e6c57d4cc3802a275448c813703a61c943828e3502091d760658df88e0f0c443a680ad002a1c1c3ae8ccf10b6215c6618179072e079476080cb01de03c4343810513ce1bfc4f287991a023fac4ed855301260722661c015121236341c68cc2999b33341d14ccf815a0a946bf8cce854b0f4438087050e421d2c3bd81d308120e8c18c82a4999f39bc25b4cc3999e0e8a3aec0ad07a200544f1838907461ddc3bd87210e0a074c09b8d7f12511c1e3a680ff062202b400a89d514221d743838919159e04dc2b58b1a8e0f03fc508801513aa0fd405685790eba39bc2db8d8d0e0e0b347b4475d90ea21e411580ad02f20e5c7a381e51d820c2406580ef01e23eb434381050116285c37f8a150f3234047f58de28973330c5c04289851202b407f80c509710a261448b80875b1d741d644b78746333c6c6428999ca02b43a68ce320c63e4473c8e3706f63adc3bb8d8f15c62e541268b5b05122eec25b8bce9c6f00544a48e3713c539e64a882df13f512e607f84b899cb2e04056874d002a338c67289d51cef25241f282df13c533963a680ff19c60c4411580ad056600545718b6b19ca2e547cd8b0b071238d2737c3890716246271acfe112b537e631782e09b070e244ad4ce584b2093412d839715022d6c5e5856b0052014c3eb8b270e8a04dc37c901299c70c44661c0c9059a36323a6c6d10e991d3e09b8b1a8e9b0c441f783d71d39187666f904486eb0fbc74e431186220dd449b897501a600544bd83cf0c3a1b44652898a8c3b0c444ba8375126e034c07f861d05ea3f9a30ece3507ae1acc30b8b7d19ca1cb2188c375002a187418889b3127e269c1f289c11eae1c9c3a643118c3a0dd4188474d8eea1c2e1c48eb6862303fc17a831086270fe47d5431181fe09bc00a80ad159e360c57c80d31292256c7e08c9f0eee3adc18883128ddb0fb41c984148c3b02b41e883d706ea005430e8949134e034c3688f1719861d2474d461d8c3a0dd405683d107ae1b443a683a919860a4c3a786ed0e151d3649f80ad0e991ed632f86610b151d3616f89c08c3b0dd47c180ad0c3a0fac7dc905512d518767c1826f1b1e37e439481dd1f710dd61ba897519c6262c1f1801512f639bc0cb874d1ffa39dc3ba877b133a02ac65787050f7e035c31c810704ee03ec32586490bf617e430e87b500f939de1ba897519c6262c1f18ffd0ef6267438282ec9cdf262c1f1801512f623e41c38ffd0eea1e644ce8e3181ae18e42644df984de363c71845b7923204dc2db47079ec20e821bacce301fe0bd400a80ad06ea27544d383e30e0e0de46c68ccf1d6d1c1e00a89a713aa2db41c689090e0e1d7e1c189cc8e0f0f8c1e8817903ca)))) (q (q (ReplayFast.packedGroup 6 0x2e4c3b986a104b2055c29d81c48207029c66b865d079601040fe88251042171420287750ec219cc388877312e205ac0814321802a0dc41d08fd683bf00541b889b313aa256c4f680d3079e0be40ef8a170e1228542ba83eb10ea21e400a89d519ae197431585c509b6152438886231b5e1ca40bf81750eb60c8c190812f03fa13ec157c43d1ade008405a82ae8e23335c31586b70d063d8c699470993aa08561b883a104290a5e0928605002a0a5c4a489a713aa034c1e58ca4852f181409283cf052e1c1e8038a0c852f181409280a70b8a0a5c1c486159b0628544d983eb01a621d443c8cd70c5603fc33486610c4603e4508872d161218e47904297824a0a5c1cb8fd6852f029c2e28125052e3f041d187750e4e40bc05385c5024a0a5c1e79003014e1714092829707461de43748cd70cba18ac1fc834901fe0a1433480f90e0e18547c18afb16120964121825b049a299457b8b0315ea014c01485df1e7a089a383ccdf1042034c51f46158ce61a1c35b86a10d3e14ec76385f50c2a09643308f0911051c0600c801301e5185681f8b8c852f181407f80a7002a26cc43c887512b624640698137052e053c07c8aee852f335c31580ff0cd2198407c8fd716122bbc12d84f516022c0a01cc3ff039a337c30a817903ca131c01c86b4824b029c092801507fe15e407f89e1045f335c31581cd1fa627947de8700824b15e41ff80a70c0a00541e78125045e3e2c26f829706e227e420182f90eea1d842fcc70703cd040e1e784030ef21ba43bd87050eee1d6c3ba82f9050a1974353832300821a8434f81390bf617e43848d4d02061cec37c8dd48e0f055c0bd873706b50a5e0538605024a08bc26f8f8b079e005420483710eea1d8414b89fd05f236c40ab817b06b619ec51b4297824a029c302822f002a07342bc8cc119ae137c1ff829703cd1c062b684eb097d137e00a80ff056e0dc41d0900e856f0ffc2bc8d8d1f160f3c3158cd70cba10241b887770eb60ada117c0ff041a05e41cb84df109626ec11789c289bf05e40f280cb072e0f3c1ff81cd19be03fc1f184df145a222c1c484030eea1ddc3bc8caf0eb61ba41a884c706ea00e435a86158c42189c7b240398cba1a9c3348321064607f4097803886eb07940658374807319cc35b8f650d4209f430a853b055e027c01c81c8898f0ffc0e68cdf098e1aca26fc3e302f207940658397079e15e41ff81cd19ae19746608409045e1dd43bb8779195e1d6c374838906a20c8c0978375072e19cc34386a1146e14ec29e81c90126288a1a8c3ab05ee405c15d420d8af20ffc7378d8d03ce3b4c0ab820d07c6410447f81371f420e8a106c1e702ae3b4c1e780ff08061ddc3bc875b0e2e0d44491820d145d0d463158cd70cba0ade81281cd1f9e339c6be420d826e137a092c3ff014e181400a88790e02083450a8a0d19ae0a5c0f280cb014e18141e78a0d19ae21e450a83ff039a03fc00a8701136627b417c820d052e079414c83c304da0f9c0928f690c5e38ba14cce27002e004407b4125802a029c1ff860510f21c041e789ed05f2083450a8a0d19ae0a5c0f283710cba18ac07f8673024a1bfc3ac87cb05320c84350869f03fa14ec2fa85fb06a2281a092c605014e0f3c50685c5002a1c041b88cd70cba18ac50a89b313da0be410683e701fe1d84092812f056e093438387d30e0a0414384c0a5055e09b43b542b78ce600541ff8879052e0dc432e89ed05f20adc0fe824f064207243ad853b1aa10ade00a83ff10f20a5c1b8865d1f7615e407f87070fa61c1414c81c904ce154c3d98cb2853301d408341258ec21adc339865d142a26cc4f683e705f20f3c1ff81cd06461d6c3e6876b0e0e09b415b824d078604945974297839a337c0bb81711c4e0f0c14c827b052e35bc680808b087a012a383c9b313da0f9c33986a10d3e0d6c29d85f50bf6055c50381e501260d4621a849f00da35f2106c60513da0ffc2bc80a7050a00541a8891903ce04dc1d08b1d1b360834023803b16aa2e0c6798a708e031814053887901fe28341928179072e2854117c1e519ae18ac2e283ff039a337c334866106e608bc11d8d7c8cc31adc7b18f6486eb3da41ba8372864b335c32e862b079e0ffc2bc89191cde363481281e71da604dc0ab903d035a1c543ad832503fa35f2311c0d303b9184621a84d88c0b029c3688d7a854b18a415245b787aa35e2277c37d06b5131e310879c896f15047db440d879e1dac3ac4375843a18bc10943538d0e36ba10ac919042a04dc59c835316390dc61b8875f13a90dc61c4837f13d90d4e6d38d9a86a318446c2432d86160dba188c2e304560fd467642bf85f20dec77142a584f208b416a85a90c46384a144c5a5003e0c32138c37306e208bc1de82bf055905b61f68e8e80830be41bd804081e307d40fb8262817b083405e82aa815713bc0a7403980720302053c015062209c44bd828913160e241d187750e4e3f0c138801512f60c44144898b07120e8c3bb899f0ef21ba438b877b0e0a1d6c3ba87610f320ff441d8837056615e44ce80f113060f841528197014e19cc33d83531341029e17c81d506b60d640ab805b03d6032c0838105014e02ac19681330db61b7438885fb02da14f4351432d879e0c8c18f86611a9a131c399873f1c650a9617c898b07120f3c47c81e7026e) (q (ReplayFast.packedGroup 6 0x3d0451c4d858da63aaa6c1c505167d2f6e60e8bdb05162b9a62bc5db1c0d0b461fc82d08f9b1f34233847108da315a6bfc5750ad92a9622f8465154935f62258890955f11ac5574d6b97362e942318a78949715fc2b6457d9ad6292c2be8bba9af7109c21184cf09753306177820b055515f62be8cc09af31fcc00a885a9ad7160452b857b1981359e2c68f049abb040403c4d2f8e7e353c6978226998701540148d5c955b15cc2c24aa395462ab22d9c66d198500c62d980308a0b141459d85091755141628385051689355e15987d6806300c4217422980aa009c0d1807c83df07bc32783550b161d1c1144d519a160dda0a8c04502a114762d7846f08610cee28e8ce68093012419d4d4188de388a69dc54d19a50d8e2908e3a84730d8c11c4d0f8bc617b41324ce999d213fa0ebc3e5078e0be420181d70ee90e961f18409074a0b02397c0e10e5d19861fa86609a0f0e0c1014cff8ae60fc40f3452b8a56395a679c02900f5339e2f08d668bb3176436c4ce58636318a671ce490c7d159e2b384f8999f0f5c7294cc386060e447304ca58bce114a651c61f1c25327e31286690d691c6e1e3871a98cf1b4469c4aa3954611bc2348c0498ab051c8054c019c56343a5ffc0291dfd0d461cb835097f70e747ec4b7b85023d62597c0331ded2c1e0148b56960700cc6c34b01a09a397a158c06905612bbe2908aee818f003c00280c68fb717043ed4aff87ca3d22577c07108b12af60078005017d19be27e84fb0cde010c2214aa39816118c60d47d38f9a2a8c3e98abc955b2a445448461151526b62b384fc91430f6c35a4873824e053241ec1cd1ea91f6e02184448f9b1f34633846318f91f4e2308aac8f9b11a42378c548f7716fc2e1833e8f4b328481b432f87b20cba3cec3db1daa1ad23a6c1f50e9902e605c80208f0b0fe41b6412d832204b23b4c3e508111d9e7b483ff0fb2079a3afc7851df91d761ec8f868e9b07dc130474987d626b239bc3d91ca91c7e2e3843e8e1f0fe4340832c8097050c025470995fe2b5c0808a768e0f0f9465146619eca1b3232cc3031bd5195666f8f9d078518a61058f1886b30f841ac46238706228230ec385118d137e0078f7c83af0fac0eb43d587fe137a178c3f305e10d5e09b815f0a820fac1ab42f187aa0bc230acd330d6118462a0815f06af40147a441d78e4e1d843b581d7056a0d5a2fcc5f91f4d181631f8d288b8b00ac387418d8b8a06322fcd0591f610c36737830d13a904961f0812481eb001c00280f48b8b005c00880f28a03098c13080930c01137e0e6861c86eb0e7c751435d8aea3ae2030c3e900c10d460b98500864b0574583406f80de341a186c40106a101061e3830d00810c861e38322862f055c3b942d98bae176c32242b786f627ea152c9a706f626aa147c79b0a1d0a2617b8e2e845f09bc1e686e0841b0fb41c9841684131d2c3708317051d029e1ee85c4807300e4053822f041203fc17183fd05120f7407f83fd04f20b6466e862b04190a2635e828907ba0b8c1fe827914860f0c1068cc1056d083607f902c841300e405383fd04f2181400a81cd041a0c84104801506420ff413c82e3039a03fc1ee82a507860adc816432187fa15e40f3902504f2073400a831102f23b4c1ee83c302520c8419283519cde0e34484432585c62db2190c01513aa21e473782b7201d0c3610e8298854b073413c83fd07ba0f0c75482e31ed233fc676865901de0a94186800901823d1466e42b787ba335c31486551ae10abe1018edf06b90a6617c83e104063b7c1ac42898032004c76d42559942080a117c039014e0b8c5c0420d87ba337a104c28903bf0f741e14039814e0f7401c416b813e040a092c37b0411040e25f8611097900e601c81031f0900e60b58605014e005409289e113760ffc2bc83cb07c610243ba8761071200e44fc84df05f217e2020c38908121de437480411aae1a7a01cc38907960f8c2048777111628b43bc86e90eb61dd465783ff01fe08340bc839703ca0dd40658351007104960538125002a0ffc2bc80ff045d04960b581250c0a029c00a80ff056d04960e683ff19be05ac0818605014e077c12a884b041a05e409289c284ab07341ff8cdf0af20f2c1f184090eea32bc3158cd70cba33041068179072e0dd435b8661071216fc12a41df8b8a029a0b5c605141a181408180a702d6077c4d9895b01a603fc00a89d50b8a18ac30a8b6d15f20e5c6a089190022001414bc13702962c6a0b5c0150c0a27541e78103014e05ac50a8fed002a26cc66b89ed07ce275417c83ff039a03fc14b8f690c5e363414c83c304da38ba14bccd70cca1714315857907fe21d443c86b70e221a243d9827196f22dec3208b7684ab30045fd8bfe82d70ffc43a8879002a275407f832502f22854092c39719ae18ac2e286690cc209c2081c015020627840818605024a0f3c3834103852e181409280a7002a0dc40ef8fc1079610143ba8727020609544a44103814e1814092829703be0f2c7e0801506e210143ba8727020625bc31189c2820704947c18605024a0a5c05381df07963f0400a8371080a1dd4393832103ba0f2c00a8605014e0dc420287790dd21ddc3ad87750ec2335c32e862b104220944a882f900820c8c0fe812f020605ac33d89710aea136c2a48daf09f605fc0ba82ae82d7) (ReplayFast.packedGroup 6 0x88c1108b850bae03ec3ec8b8b090a29c21e9c59d0b2a169c0fd81f506f202b437583d307ea1054416838910520f6c6f9833f0d4e295a1e9c0ad06f207dc0fd882f101e073476983f71e8e0dbc3fb838d105a3c842ce81f90b4e0f4c729482f815a209c06980ff03aa1c0451f882f105a0fb4419c3d719bd20be07f84011e211bae056837903ee07ec78e8f47101e065c0fa86eb08ba024c13083f906da055c41782e7112220b2417c80f01fe07d4413870101a62c1457a8ef114c91bae056837903ee3c7479588350b3a004c41784590dd62d8422588328dd70de40568f1d03ee07ec7a3880f0dd6035441946eb86f207ec056834903ee3c747a380130b3a3cac22c8afd1b12055c417880f106a076439686eb1fd620ca57ec80f01fe07d4413870101a62c1457e8af51dea36da795c1fb1d593c7605687f706f2002c00e81fb03ea3c741c5882907a60cf482e814c9e430e2c4144f1d8fee0e344164b7996f23c661458b529e2f290c66f4f1185ea2be2787c3e51e131e940ed4f058e4e3bfe7ab883289df0be427746c79c461b1a77bc6831d4d32a63368ca89dc708ac68c4a9f802a237214dcaa5153d03060078005018104a61f88573204a33fc19881cd07ae343436a8ccf082e0a6c0944cb782d20dfc33d83e9196d3b8679181da9dbf2e4c5c4869117153b6e2b98e5485030a0465141e387f603b40f14ca1994234d276cce790d913b56341867f0b51220e80d80091c11172613c888305ca0b5c66e85c9054d3b362b886d307e61b22763c61720b93aae27e8f0f09f11df60d8877d080d3a9e2ba86c49d3b0f9474dd00503b53a5636783db0d613a4e2b886c91cf21b2a747c02900a63cac1134e8d812e00fc0064e7b8cda40ec82e4e798bd21acc30481549cef154473f4cd1826e0e1c66881d29b1f06646c74e7180da344a737c04f004a3572732c4c11b222d5a730c3ff198d397e2b78de69cab13442c3417d82e605f40594e538cb21a22722c5cb0d6932b6305809b094d00360068cac8cc30034330475d801a1d723cec00d0f39195600686548c2b003430a4711801a1c4271bc00d200137960068de49ae300346b84e35801a3eb2618c00d186137ce0068df29c4700347b24b01801a2c026b2c00d1ac90d7e006835e9c3f003476c4d01801a3402709c00d1da937f60068e8c9bf3003473842b1801a0ac26b7c00d1add34ce0068d328f0300343c04155801a05522d4c00d0b510086006802080f301440cf80788bb310842ec4deb8bae014c0148deb044e37e41c2807c9bf316c46fe86f49bd7014c2d880290e821d1468e86f9040e0e2c03e4dd59a22165c2534ba9974e2ea434c8b849ba33cc470f4dc98376121c7888dd1095214626d2cda514ea117c5394da588da119c5cb4441807a11026c7c02900a201f2679c05319e52d9e02980290fae33cc3d482b301fe2d9a6c3c22f0eed2bbe08990208be717cc5774d7b870e108a6bcc4db0a8a13e26a3ca43078502e61de83b3067902ce00680b3017134a659c8a7103322c722e4c00d0b92359265dc0091b493216006870f1ae12c9e2858ba4913f07b42dd80371d2522661e58d06911703b4766488384f20b9416e4879878e0e1c20348678ae21b1242dc4d31d69212e1fc86ca8a6315d4298482581962d72406cff920551fce2bc87588edb2da45e882b916111d663688d28825304a41e14605838206dc29a45a58da239122d0c3e5206d105617384148afb0b9c31f442987c61022006c4290afa00322cdc6d1014d10561eb86d10829164e1748b80885339fc006442787ca3f72212c0ed1b1909561bd83c704aa07a2211caff19423baa1f7c15f16790bae3cc862f0991007e09b81ac801b10942d0859b0b26109c2d2842305d621e41e5800d003e35e43f9838907461ddc39081d3014a02b444584bf0c563e8a00fc2eb10f20f2c00f8d0707461024433838907c60f9442d884b0eda209200fc2eb10f20f2c212842708461ddc3bd87210f7e074c052888b097e35ec30b8428801b0bac43c83cb084a007c0068427084632ec1d187770ef61c843df81d307de02940a5888b097e12ec18786170c5635e478e84299fee220a1f7c2eb10f20f2c2128427084610a40e98899014a13fc44584bf0d4e2c9a175c59b0b420fbc1bc82eb1096321442d83cf084a351c6c3839f0726203443382f907ce0c8c3ac87611c96227c36885750c09351e00f800d1a8d361e21184290cba13fc44c43ef883600e41f7441b8da2106a1f7c2f30fe50bae36883ef05d60f5c20c42eb85d600e43f94c85990a0bcc6e44c85861e35e2212c12f084a22644068137190a216a6bec689052b0ffc14a434187b60d02642c423085219b427f489187ca076c39387751fb910966c3889110f235f46ea812f011a070c2128d8f1105109604684250846117464283890706216c433830303023d342ab4de3970a29c42348b8a9bab37546c34d7d9b0e35f46eac1c1072e363c4418dd50a9222626eac8670b3610942d28423113e1a2433d8a7f173e118c5d54d8f8aa622626becd79112221e46c3842507122e1444c85530a92220c6be889e990b29c45c184631709018617c837f0cf60182448c3d70b26166c6c388990aa6152444186010da216942cd85fb113e109471c88670d12224433d844b1909361e0978899084610a427d4cf199e2))) (q (ReplayFast.packedGroup 6 0x2f3430680071a850a8e0d1825b172501a65bf825d14fe00a4034806d168a2eac3c58bc3091a356c1518b2517aa0664090870c906b06a40d18bc31ab62c92419c827178520be6d5882d8d322f52415ce0d177120a634e8bc2904f096434e8b92904b16fc2de86ac8b93110c222855989523562161c56d0a2a15ec2ac4193801200140c9423587ea09e416b823507ba17246fe81cf058517261ee83f504f2290c69585c886a715d41a94299878e0a6240ac5791cc1203e2a48ca88fdf0f1c6bd47e788ce2a921a9c18106a516ce2a28e5e836b0f6c2d94151836a05423f2c06d1801147e2588cac88ff11fc28f404187060102104c3cd04111f8e8128fa88e231c44053429986f60a62163c3e3058d04961e38124857f0f1c15f47e1870a392a25bc385096d1d9e2bc8766898f0f7426347598aea0dac1408ed48e9b15d476a86c88e0315d4361c3d707e61b4476c87588d57035426446338d9e3a4a20cc3dd0c5639721a7c1f903f60d3a01ac0350fd1103e0fc81fb07ba290c1a7c0f307850c8626985551aed0ad600d85a30b2a1b3c2b886b31caa18b2079c3ff170207dc009801907fa1afc07e8af9104a0ff4367884681e316742ca80f10c661d3200dc03506421fa4079801b0e8a0f7415a8d8d01920b4c5c0401b806a0f2c0fc81fb03ea1f7c1f284090eee0d3c00d8b5b15c6295c1e183dd07b61f843f2828705162f3c10486ab17ad0d3e01a82b58d9e1fba079c03506421fa41e581f707be0ff41ff83f90fc61c043f384090eea0ad436780f2856b0f7c5b58b0b056a0ae43b58bd3069e1b0c5ec432187ae0fcc3688a5719bd03ce35f80f2859b0dec17c832083af208469a888c806b00d4166801510ae21d41c483a30eea1c9c207882107ca075a207c035059a21d400a885707120e8c3bd87050e8a36341ee80cb19b620e2166c2cd05ce10ba166c3f30da20f5c66f80ff081e1c0400d8419059a105a3fdc5710d951c1e1c683890ff515f61e58cd0863b17ec242415390ba0f9c42140358b4616742b880350eb215f42174035904e15c4367831d1cfe1674005801d0b4e203c1ee802f0d12390c2a681530e0e00d41d08b1c901f209c2b886cf063a39fc75a880f0b3a165400585a70d661ac47818efb0ce220542a28eba904f15c4367831d1cfe3ad407f880f0b3a002c0fc85a707b61acc7818efb102a0eec729854b0a2e33bc26a48158ae2004c07f85a30b3a07e40fd83c31e2e1b2c6788a47147a18fc77c8d971de60b8c796440f839a103a407c0ff0d9e006a0ebcf57111903ce0fb801300320ff435d83f901e6208443a884710c61fbc3b680d30706005457b885706aa075a402c37906dd1ff633987f7871e3b8a3ecc57303cd18ce0488600817f002c00c80bf0fce18cc41547d596f22b7478c8ace8eff0f841f1877f082a21023c2c5410cf61a823a2c1cd0e891dfe1f283e11029069e2a081a6882b07dc0fc83fb08291d7e35087d507451d161ff8cde8e0f201409b88528dd702b466844f78a46157a242c4070faa1a8a01ac035109a21741c387fc885f0fcc217443189a63662217c1f903f60f5c6a3441581da0b5a207c3f110650f4e6d28d6a863b168c2ce86c9063a1b121c9c0d502090cfe1f083e310810ce632e8322863b0ff431f41d98b4600642bd8e90834f057c74e401b8016006405f80a7003500d601a837d06f61ffa01ac7fb0702213a017c1fb03ea0c7401a865d005e0f6c19f409585ea2b3a017c31d06720fe40fd81f7005e069c03a81d91e8e03fc0058013012a00d4429839301e2125c5b943938cba097442b854f0d3507660fb81fb06da055c40981d901aa21420ecce0f03b10ce601a831d005e03fc00581f5003202fc565831b15a1069e18e81f703f61e140fa81f7063a099c01a802f00260d240d38acb159a2b4453085b9063600a410387330e761cfc37c8db71ada2b545708d2d0fb22b6422e8efc834f03fc0058019017d00d61fc8393063a00bc07f859503ee002c0fc85a703f607d400c834906de0db405f8acb159a28f45688ddb034e13d42788ac715a62b242dd80350e661cec39f87871b6e10bc56a845d0fb1069e01780ff001600641c980bf147a07e42d38595063a07ec0fb836d0786376c5688acd03ea2b2c56c8339158e0c640d383d303961a7456d825d159d0f4e33687fa86730ce427b8d9b15a606cc01b85bb14c211b43af8430872703fc0058019005e02fc56f431d81fe002c00c8349005e0e3c1cb80bf03ee2b340fa8acb0b2a002c00e85a702962b1c0198393063a2b7c3388acf04b6096456d8a610bae014c11387410e8a1e7c37c851d06c22b4c2788ad8872707dc56681f515962b3c12d825915b629842d885d700a63d7a1b3c829026e1fda166cf4104b228e2017c0ad005d03ee38383a2805f0f4c017838f072e0e4c41487f7105a0f1c07d82cd101e0f943bf83e51e090b361fc8ed3106a15042bc8d8d03ce0d9c36486cd059a2dcc5ba8581107103ee1e9802f072620b41fc838f10520f1c07f8019104e0f8c20187750e4e4124416882707c63bfc407402f87a603fc017882701f60fdc407870101a62bea07dc02f07a6291407f8cdf16da0bd42078b94805f07d41e98b55005e07dc5af8a450b3a16542d381fb06920acc1fa8d891be60dbc07d87411a3a08146a68b8d0b721aac5c840fb9b6e) (q (ReplayFast.packedGroup 6 0x90c2088b5916ce2da2028cb7f005a00cc5e48bb9092a20ca024c0331792175c245402d809229fc0168033179200a45cf802b00b900b65bf87410dea012453f8029173e00cc5e485af005a2f0c34b869d17aa2e4c5ec8841082201446a08dd1032e2c9419b8243074237ec5b4405180a61622016c6f500522e7c0248a7f00562f64016819700fa014c028805516d22d142f98baa805b1bd40148b9f009229fc0158033179217dc03c8bab177216042af8521168a0144016807a80f31e340248a7f1e16140c2af8581177101ae2c08bd880932dfc024824516d10126024806996b2093c5bf404980662f245bf8049175601a43a08259104e2e4c5e18dc100e501a60148b9f006e00cc02e8bc880932dfc0148b9f006e00cc5e485af04b22e4c024878d0f2234743a3820706fe36da024cb7f0092045c5dc404999ce140c0198bc916fe00a45cf8827178609645c9803700921d0402ec79f1e7501260198bc91b6e37041a48b450372220a019c03300922e4c12d8b7e80931c340148b9f0092017437a879f1c2d01762468b6900a600a45cf80490b8a2c940158efd17862ee40148b9f0b76124c02e82071c2a0c3c5ea8cb309ea3b4202ec73b0f0e385a024c029173e00ac22e846308da2eac5e18bb90bce12045a28cb317aa385439d86f917b201e42c0802d81fe1362014c02d179200a4019ca7f04ba2dfa016c02914fe01ac019402980522d64024860d179100a601680491792356c5e1805d175611e46928b691c322d140d0802900d2345a014c02d00922f2402e8bab1a4a2dfc23c8ce117aa00a45dc820104b60c6c5c9405d82022da401680491792356c5e18249172601745ea80c319c1040601680491792356c5e18467024600a42e0804714aa1e2c2f08b451772386c2448d4309522b842228bcd09da16d4102828b1de21ccc7478cc3032e1cfc1a480ff020238cc58482b303c20632091c02d00922f242e080470886030e2448bb880bb16e40148bff063638a2024c02d006605bc5dc803308ba00b424384b509662f0c5708bcd00922d647788197034208f45a240498092030c5b440498066117401685d70092048c37a86f31a3a353c0df84351772121c23a84b509662f0c5d58ae1179a01741028b4502a22d620dfc033005a05be2238bd50d2e06fa091c05300661174016812316b200a403e81971772121c5e181a1168a05bc11ec047086a34f2091c361009300cc22e802d172637ac5bf8b59009208f4570829f043620b2024c02d0de61cfc6e08699168a2f540918048847b009422e8efd037d030e11e8b93018620a20dfc51b178505be22382a28187146c019c02d19c22f5434c802d19c22f540198b590b9e13cc0614033972600cc5b4824316fd00ce5c9802d19c22f540618b7f04b229fc02985d702de00b40238a55037e13cc5b28e87179a2ee401984b50952049c0918ae105862d141028ef1175634bc399416f805a29545bf825914fe11c42348bc317562ee40df84f300662d9409384a90585030e34b8bc28067011c279814c805b030c5c9802d179220b40b780331756030c5c98319005a2f245928dab09e229fc2e7846904521cd45ac416f8a360c62019c0c317260c640168bc908ee00cc5ac85cf09e220b2039c363168900ce18c80c3172600b45e48033105e29fa019c07301862e4c0168bc902de2da40198dea82df0c6423b8d0a80e7030c5c9831916fe00b45e48b250baa175c2e98bab16d22f4423b823b1c4201cc12282cb16b22d142818a7f19f21f1c028819902420d240b740c396fe00b45e4884116fe1624592836116b2030c08a8a7f00a61164003800500862b842e48bd5165e1ccc39d873f0df208946798333056603fc07b8b088b9311640218ae106c22d64061811514fe0c645928a550b92363c5dc8dc91689172637a8d1d040a2f343538bd888b30d845ac80c3022a29fc18c845917aa172c27884450a37121c5dc4459964a0c64597873b0df233cc07f8bb9090e38145ec411584b22dfa061c36116b22dfc019825914fd00ce22e802d1792087418c8b7f00a611a45d58bb90066001c00280431df22b8406187330e7e08941598e0b0ed9030e18c8b25165e08145ea8f13179900ce18c8b7f14aa3ce45e68033050a0a2c57087af096a04542c680c3166a145422c40339e722f340168bc9164a00cc18c8a550f521ccc39f82250566146c3208bd08a3717ac31f84530b1e146c2e44361849a2dfa18ccb7f106a2e4c415802d17922dfc41a8b9310822f0c18c8a7f164a009c2d8884d16d2014c1b08b030dea1bcc0ab8d1d0e7e07141038227061e0d241d0841117b121365bf883504862e4a420c5d70b1120d60168829179120ae1268b588b13090c5b4431986322f0a245cd0b16d10c665bf802d104e2f22151c69717a9094616a8f3680d7122c5dc402d96fe2c940358bb91c36096c5708b93005a097453f883504a2091c5ac831904032da4584804f1c362b846ae86f50de6347439f8201040e08141428589179a0894786876c80d70a8c0358b6900d21c32151c2a30e1b2d64306c25116fd0a8e59282a316d212361238b7e85470a8c4158baa85472dfc12e8a7f0066170452a8bb90222386c2448ae1054612342338bc30c1a2f3410287330e7e38cc15984d901ee15ec00385c88c1b12240888d22891b014c03e8ef10de6) (ReplayFast.packedGroup 6 0xbc20a8871049e21a42108455100214fc12288191b6236340ab80cb1d95115601783611cee21ba122c41506c200bc438824f10d214fc12287a30f2e0d3a20ac02f0829111e36a8586882b0d844368361088e206473f824f10d20ffc20b8db10a4636d42fd8414888f0d8473f853b0a9a200412788690ade10841a787930e4e1e6469b84c510be18bc189442f8daa16121b0c3610a7639fa20ec7b30c0110562b8841f08421604629841518e5105e6c68e2b0ecd10563d98d5286c30d842fd841f08421b3c23987950f7a1046325864d0c5e185c6ca86b286c3093c1b0881b0ae639f42108db11d6a1b3c22a8bac86c3093c73f83611006154443e434f883e10841a7440f80e6006c21e84fa87b3393435643c58cda335a1b3c4531a261634002844286c314ec127836110fa151443f4361848a107457f434f8bf611ca1a0c6cf1d6a03246da85e909aa338c30480c90c1e167c1ff8db11b6a15cc0e68e7f1dba1ab4663852309d2139219fc3bb076a048a18cc3fd0245093e42d8eb5099a1fb41278eb5099a107c21086cf098e20c406280ad15d611d4574424f9d6a1334127881c8597096c12c84a085870c0c1c88eac856b1b541eb83f119fe15cc20b85850376152c09442b18a9e1612005c2e50015093e1278e7e85472bfc2a0872b0f42091214fc6870a690a5e04781c8849f153c2aa88070a96153c449853b048a1e9c3988aff005e21ba126c3f902450916210815f0a1d090e1aa8e8e847b0ff41d883b306ee08d635b82e084530c0c1a0420187ea3af20fdc3c7026e37820fcc383070a0dfc48141f797062e2c2308b8483eb017c22f85dd0a6e385a0f0c1e10d661ab41d783db0b96360471641e189661c7a0ecca9f13b5075e1fe82e519d9002e0058234837f002c36141bd80161c020d4c00b0e990636005875882fb002c746416f80161b1a0aac00b02f9054e0058ed482a3002c73c4123801618ca059c00b0165045e0058c84801b002c006411580161982085c00b0f390406005861481fb002c38840f7801638da079c00b1bc903c60058d708187002c71a40bf8016388a03ec00b1e3501e60058e1e80e7002c680406b8016384a034c00b1bf901760058df880a3002c1584035801634ca017c00b0f0100860058154803b002c2d4401b80160082009c05b1b71002e009842f005e014400d805d0026290c00580690e0d002e0098b811486103c005801d03ea01ac0a58b1b06ce01cc5bc803510ad01ce00986a9069d01ae0098a4300d30f6c1a740358796101c3bb872103a604dc404402f803600d4009840f148603c40798cdf07b600bc1d0405d8026015e3678b808037015c00d405589a23ad200dc87500360144009859d0b2a07dc0fa850106f220841e5801303ee07e420387750e4e075c42381dd019639ca00dc0130b3a16540fb81f50a020e5c1ce801b0af20ffc00984150b4616742d380f10c7e0e846be86cc80a30144009805d00aa0f843bf80be80ab004c217806910ba0fa402a881680d30cfc0a9405d80ba00be009842f005e1fa4005801d01e20e5c1c787ff052e213a02ec013005e002c00e83e500ba1f7c0788397071e1fd40a5874f102501761f18013001600743a28579196a01543fc83db02961d3c41f40518026103a00cc3db0ce1004e00d82f300a221ac00d85a30b3a004c40b8d8d084a044431f88430c722ed2009c06903aa014443585a30b3a004c00c863f108603f43d6405180a2017400d888d104201a4423872f05de20e2034c2e90035017600d85a30b3a0174174863e80bb365400d82ef0569014600d85a30b3a1d140288ce31b2901463a283db00a2002c00e814b07fe07e40fd81cd03be0f1400d85a30b3a16542d38809111a3e8c42b8cd1026e10943a285a30b3a07d431f8847019218e43548b3305162ca202ac4250035014602b801b00aa0ba41e5805108121dd439381d7108d015e00d801d0b4e15c43678eb51cfe391c52b854d09ca076202ac01b0b4616742d38db1084a0a540bc863f1ef101461f183e5102101261ec865880670ff43fd40318ef214ec7f8402d841e40c2015c54b1b4100a609080570dad00060198bc900522e7c000846f14fe01a40158b93000211740148b9f00662f245dc8461175601242378a7f00ce11ac5e18b7f1a16045c5b481bd164a1f1c399873f1c0e01ca015c033179200a45cf800108de045453f400197722dfc0288a7f00662f2401880790f061e2439f86e717b2000402e8b928003014453f8001175601540148b9f005600c403e819700662f242ea80790f06353c7858503005a127c03584cd0ab608a434c8b2509ea2f5203cc0331792014453f8029173e00ac79d406b80a229fc0008bab00aa00a45cf802b006201ec07f8033005a127c03584d6806300cc5e4802900a22e7c53f80310de900060148b9f00a229fc0198bc900021d04018c79f0a390006016847b178600cc5e4805114fe1a5c5ea8b7f00f22c24088806d0062030c5708001032e06a40d081a517262d14592833704862da43eb82b301ee001c6cd40c396fe014453f8033179238740858d5716d100c65bf8029173e00cc5e486f50f3e2f643538bcd006219045708dd317a101e6016847b178600cc5e48029173e014453f851d00a229fc0198bc900522e7c0278b7f0f121bec3738d4103522e4c5ec805d849a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd465783c701ae18e464c82ed0c92041c16085fb1de23a7a0ffc61b03fe0a422e2cb7b0b733aa401a4495879232f21fdc389128d040e0558103125e285c00a89e713420f3437543398c72364a095c65702561392081c0ab0206285c4b8842707ca1252081c10304f202ac0e683fb03be0bdc4978a17002a279c1e38387026e0e8c3bb8a2f0eb60ce466b45af9d5216a631386210039040e0558103125e285c4e28971071a034c07d45a78bf22ce2081c57907fe02ac4978a17138a00541c683e313ce07ec51780a5146e18ac7de81028b471554682459d88d211c45d2459587061f3a259c4b3127a035c4b440318a361cca014c0310051162e018889e83df00c40f7458980621b7229bc0310f69148601886de800700c4001451d80621b9228dc0310dad144e018876e8a0300c42c544f380621b62278c0310dc5135e01886da898b01dc08444b381a603544df44a1974216045cd44958eea1c9c7ab8a34891b0e047c0448b84560b440658c36813b0ffc0e683d70fe61b44797809d1b5236d2210c3dd0245107e1ed86170d4e107a190c777113102ae21088ad039a23b42b9812911ae0ffc19086cf0246229436486cb098e0f6c2f488c3070e04dc1d1877b11d21efc055863b0916116e30b8244815717a417a8f331b662cb476e80ab0d5904a62b983f107ae1b54094880d085d108621086cf11d9108621088d707960f9422d83dd092a0c6445c8409091a1dd224ac45b014e3dba246c7271a6a2392245cf5d0065116e21088d707ca22cc81b877b0f7e116c45c88ed0d9e00cc317863b0c7a23a423bc2930489116e459872f11c9108601788ec883f0d140fe8f6686c317ec64c432191da39dc47442e19d6a0c842688340837f17bc0df42978aea0a5a151c57509b61ab43598669052f0ebc1da81a91dba1b2a127c553052d091601a86ac837f33f422d806d03c900c61228897037e091432e825110ee0b841518823049e21942bc83ff048a00c444e84211b6232ac65a8157101615041b087a70a1d0d861e582450dde1c7420381ad07c604dc424885901da0d82127c245037e1974128887705c2093a151c245037e1974128887705c200c444e83e505460a6443242a3848a00c444e81bf0cba094443b82a31016107c0da8858883f091420f888e88eb08f464f441f848a06fc32e825110ee0b841e782e302ae0fe41f284070eea1c9c69a81dd1092032c444834f045608f435a8c9f0c3e02fc578830b86ee0c2c078434f8d621ab41d886250c3e02fc0b78d7301e10b8e1f28ee084a30f5c75241bf848a00c444e842104a221dc1eb81bf0da215e469f882310b20b8c4328e391016057c2a081370716143c7bd81ac85c7108433d816919ea32da128c24505c20944432824f87c20914018889d0cf60a644118c950eea0914018889d08421e6c127851284a3091417083cb0062227444784771016094429e88811fa2208c1f28ee11dd614243ba87790e4e1ba47ab8d350d3e1fc442485f5011e0ba47734251848a223c1708477101600c444e82510e4e11d441183e51eae1fc41e582451dd61dec3bc88890f2e1ba41a786a5110217d42a9808f086a133c2504251848a223c170825108ee202c1e5841f0eea1e4c3e587cf069e1a9442488810bea154c1cb822b01263114133826905c6364223bc24500622274151854110463cd423ac4210f321e6c287815703ca1434065867308e73dac265425187f2091417083cb0062227482e81b50606202c1518541104609443d3879b0dde1f2c3e786a10ffa2122128c3f908421434287867302ae3da41bb825103c90b86122838907060e3442c8865036a202a14cc3cb02d23b820bdc3f90d021b32018c2450aea0a6424586d110ee11cc1e580311ed20dac41188490f9e1dd4393847680630914018817b0cd2225a0bdc03102f61234122848b0da221dc1e58473053215d4078801d109217ac3e7877b0f2e225c26d852f0a7611d20bdc2450cca225a018c62f048a122c3688877079611cc14c803105c21254270865b061621940bd820285c300c412282e10d6912561228031091618bc3688877079611cc078884902f61f3a249c4e11f4905ee3bd87bf05261ad2018c62f048a122c368887708420f7441d8031104616843ba8799098a223a018c24507b6216424586d110ee11cc14c889709b611640ab818b02f621944058eab07c221e409b8030891b091424586d110ee223c31d8849079611cc3e787750e4e34d441181cd0aea3b7426d88968917091414c85750d920fcc43b8db510460ff4424888f08e6038407d4299848a1a1c43286730916055c14c88590aea06fc09288768533122c29185290aea09141ed889720ba0544772829902a6208c30581cd0ad9122e1228897048a15d426d86831b62208c14c81510d6e0ed476e803502a61ab4170c62511110a6612285750ce61a1c43281bf10ee11cc1e58eeb0eea1c9c1f0888f1a6a34dc0ee88491016032c1fe880f10b20a6410e888905c206341d98c9e891300d482544599ed2136c2bc81e508b214ca243c137071632fa23dc08b06a2021400d44798aee01e40f544779a6a223a0a8c6b702a111d62a3834f110111ce122837907060e241c6886510b239ac40544598a72151c715445581d2039400d44158af206fa1b0c0150fe1093e0ab8db0848b0d84017886d06c2) (q (ReplayFast.packedGroup 6 0x34d4514421980ae0d642c98999043227e450683e507063adc3ba87270ec207a4517838307ca0ba45b6839d13c203ec0ed80cb02ae0a6a10cca0d0b2616843ba872704310d664dd899906571cbc514432185d218d214dc57505f228b419586b71b5d08661fe82e9072e122a0f8c3cb03e207cc43086e10641078e06580e11b1a256a0bbc1e301da05c40bb80690e19075e33986b706b208740eb400b87fa0b9413c83dd001603ac521829b1a56086411b863d03ad1c3604682e902311c1e1c487ce8e03135c78a4143827a050c00d46ff946a07ec4fd46fb8a9218ce26d86328c6b0e5c52946318c6a18c429b46f982a6124a37bc5491bcd1bb64d581fb127d188e49b81fb1305059e0b386231ccd1bae28e853683f70e0c0fd469f9dd6101c1f1893e8a131a94284869e8dcf36340658d928dcb1b2c3648dcd0bd23ccc34485171db915de1ed812283cf15dc0f3469187c60dec17c8d870a4d174633d812489430b9466e405780ae248a19ec2551211015e0178057067911de1748e3c867b244c19e88fb11ea0f8c2968775195e2474397863911de364c1ff80cb0f810cf648983190d9e00cc1ed862f0c7618f4482838907461dec3df8477123d0c2634e903e8543000466a8bc10d222f1a016c3dd0c4e00b214dc27907ea0c220fcc7d30f9a0a6a02bc6cf00ba015c0fc83dd0d9e1acc15086b11d6a39fc789853b0c42048c1db84c700ba0a1469f806b0cce17441af84a116d62d6c78387330e761cfc37c833d04b609645e58a8100a6350219ec33d172a167c7038b4686bf0d7c2f888668dc71094478466380f6198c3e286f68d43197433486650d4203c47fd46df87f21b3479f83768dbb0e1c1d146db95fe1d247a446d9826e277236bc3e90cf6345200fc387003d1aa61e182831eea1aa2363c191167d1b0e1c790268d570ffc0e6866187ba0c0c33046a989be079232dc45d0cb51a661eb86978da20bcc37646799a363da2330cfef071e1e3c03586850462346232dc62300f5195e137841e80071dc4001464b870e192a326c4db1afd192e1c089ca8c673b9415142af87020aba195c36b06560b6a2a3c0350a8e3aac6d646238a361bca2e4c22b0fba38f21efc3fd0aea3ae431d81a90d9219fc31e83dd0b5200b210bc3fd05ca3f8c52183fd05ca09e42e48e03193602dc10b83de8c270bcc75742f185e2129a10cc0690b520ab4155827d1ade086400e45b18716007a178c61307850a6636882f083f70fa414c41ef870e07ea02dc05b03dd121e1e78486820f0fd408343698b62081a037c36900dd18761fa87f680830f8402041ef8bbe07ba30dc3850f09183e13d827d094d14b61f1903683cf01e40f3452787921f3a228c57708a2149c296856d1ed2183c31f46158a8e36b222cc18b0d0e1162297c5e70a5d183668f8f4f055117ce21d84fa8bdf15d435b85388bbb188471f429f83020a7a2ebc4db09f513866d984e0862715d418945d588763b2224fc547093d174e01e803b09f51386270863e893f00d422885fd093d02e610580b8833f067c53444f189e22f2a06bc6411761034e06b80d312a9035e06a80d7127117262ba86210c4e30c40a9836a8b8b0c0c1c7836e8b3f369c69e453589b614bc0388dac8a67179c29a45138cca13e6078818c89e311845d640d381a626ba0bfc5330a5e05fc24141f9874207e45ca44eb839e40e2271cde3007a07da19dc33b016a006a270c27d055913161f2871a8967188c4514427871a1872121c5df0b76090a1fdc07503610f7e6188b008733340c0f243938c1e0d0e04f84a683f30e4c0fc8342872707e41c6838912010d0e485838b138d0cee19d801a868310ec27c433b9ade028a196c4e10cb50c5600b84e31c7d09ce0bf827286130c240ef42eb877240946b7427382ea006a0ffce411b5902e605c8e69068507ae1058cc905561a9c7d7410784560e5c19641038d9e029a067c10303d6041c06785710d9e029c0ff82eb1d7218f469f862f0c7609cc176c24520521dea175c0ab03d6040c08380cf0d9e029c2b881ff06323ae41ed862f04e61dd43cc8a310d5625b2139c3a3084e0fea0ffc0ab01f212cc5874103819e07fc0f581070d9e0f541ed8f51020636d406485e90c5e06fc26383a304e61dec31d87bf08ed09ce06785e90ae6073417a8f331b6630946018edd20ae1ab46ef84eb09d20d245f18c151872117c19d41ff819e041c36783d507b603246da84b90bd23ccc6d9859f0b1e19c435641eb820e033c05585710d9e029c4c480ad141e07ac4ac82df01aa0e4c1ef86ff05d61b2a0f5c6cf03d6245c7a88a1283d71b3c1ea83db13a60ffc053898907a202b42b881370716074c39287230e0a1c5c08284c5019628140f584cd02ae0e646c54107941602ac0678a270796041c4908179197a25920bcc6cf155a15541a04107819e1b3c055838d07461de438b8a2b1a7e277c09b9015143a153c73f4103871a0e2448340d181aa03ea067c0ab0206041c4d080ad142e00544f383c711360e241d187750eee1dec390874b0e0a074c0ff8139026628d41c9810512e2032c06880cf03ca13c40ab817913fe0f8417c81250ed619e433a82730a250a463a583c707c609bc18a822e820f285c5178a370c56335c08385c51389041e00a89e7145e335c32e8197146a0f8c1c483a30ef61efc38287770eb6) (ReplayFast.packedGroup 6 0x25ba18ec53d06390b760da8fd112dd08b603988ff11e20f8c2968775195e08b447f417b9b9a05ea146c073080205dc1e5823f1f1610041b884030eea32bc1468f8b1b1a36c4065815705ba0c264d3833913c50b767c582dd067227142e889aa85bb28d42e889fa85a31dd465782a594660ce44e1428d9f1605fe200837102fe100a11fc23f00e63f4449f83cb080205dc296817f8eee1dec3df893f129225ac0bf8639051a0a6e2678c990bf62582146c0a50c92185c1458e64847f0f2c03988f111fe0f8c18484030eea32bc116c9290c721b9a114c4c1097a10f4252801a82ff1c8414881d281b3412c0bf407380e610040bb822901b2042e085861f0c4a13e40a986670925042e4508b7b021619ac31e818c81b30f2c11683e508020dc420187750e4e0a040b380d903b9059e2ba854909b6076c0ab823e82cb136c27e85f30a250366200837107ca100c3ba87270eee28cc0ed80d913ca27f444a82f9041204e40b280ff05d202340b38a6e85030dc41d08744847f36bc33f84f9047719a41a0422d86261a1c31d863d045a0c0c035810b065a189427c422d87ca40dc3ba872703ba0f9481b87750e4e032c1168181064108b6189863d0c761a1c69c8575125a076c26d803502ae151c29c8df51a1611d427c422980e610040bb83cb045208b4388880f043508de48788ff0d222422116c3e5054a100c3bc86e90eee15d438887230916086c17c854909b60824097905109fa197434882e302ae36bc3398703136d08263ad872103a60c7c191828b050e0822114c07307ca40dc3ba8caf062618bc343871106a606044e1826f057a08740f8c39706e5000e2ef80030cf90726333874d01e23464140823700d505a60ab813f872e1d6209ec2e9072e0b44601407387ca10040bb83cb00e6072409e813f02d20de420982e903e21e940ee41f181960adc0a8c3fd07b63d340a88d5482d31bfc1f281d508061dd439381dd03b6037406c85f907ca03fc174808d073a2cac54381f10242009c380413f87ca04fc81b413d88020dc419e83e5080205dc20187750ef61c9c3df874f027a0ff415b86ff03ba037406c82e301960ba411483b305ae0b74116862f0c7600d47b8901f02d108a60a880ff05d2023411d822882a3327c31d863d02a203c4080803509ba35cc35e86b509fe0efc257423b993e0ff41408eb305b60ef41e0822d1be6040401a84dd1ae61ad427f86b9095d08a61f28b2b150e07c409981390e010726039840102ee0f2c1fc847707b60c0c11d837904523f6c33381c901e21d34140836f046e00720e4c3e50392055c78441c9845219b41ed8df703fa0c0c7ed83f907ca409c70881510e7602fc2518ca304da40dc11f87770e2207243a58557051a02947cf423b87ca08ec201424183ba076c0658157053508ee3ba872707ca08ec0ab81da84770f6c1fc86c3071e37dc70882410476054439d8bfc88ef10040bb870d08ee0de41848261811a08ac174870f04d209842e180f1050202fc10047599b120ec4046822b05d23b0413482610b861d3223bc3e50796100c7f283e50e1a0f2c20187750e4e07740658759076611da3acc15707ca1c341e584030eea1c9c0ee80cb05351d360a88281017d0a6e11582e90536054416d474585d22db2386c70d07121c8a386c3e50796100c38887750e4e01cc0ed83971d3101ce1f280730e1a40dc0ea83e50eea1c9c0ed874d0bf11c36200807306e201cc1e5874507ca0f2c20187750e4e04bc3bb872103ba032c19e81d3014a1c323a7c9cd03d2279a19ec92f067a243a3a2c7110e8a0a943a6c147056f27f40fd8a36854b0a9439782b70e451d161f28403027f1dd409ec7270e9207a4398407387ca40dc039813d07660f943ba872703ba032c23b4073827a0f6c1d983b1080205dc1f287110e461c2c1f287750e4e076c0ab81dd01960fe410d8073072e3a0a039c13f00e602cc051421b93861cbc519413d87ca40dc200817707ca1dd439381db02ae086c09e8711125a18d682e85f18e76187209ec3f9028e04f41c890271c2217c434081510e761394359810b0d72128c64943098712242210dc3cb080205dc3bb87790dd21dd439383e503ba076c184815701960c84390812f0796053c0e98c9f014a18d435a821b05d21f52184c7230e220e243a483090e891d264e2872f14691d1600081570a160e5c5c28cfb06e50c2633981510e761ad432e83df0a121d7c1cb830917191cee30f8625017d069e1c681a68e6b254425b89708e6326ac39789fa8e4b259c24689f88e47269c39789e28e3b054414080bf193e28da38dc1dd03b6032c0ab85c88e2324a439788fe8c6b187c05f85c985d20a6a2d0c387198a21e2149c29320b9122e0ea89ab043227ea1efc1d5138a086451a43599a6e27fa14dc3f50b910866650869e82d327d40b48a2483af1dd43938b7c82ef283402b81d712ce08641e5817713760f8c14a8d8d1b623f4451780cb02ae28a44fc8639070632e210cc999079210946c68fd11376032c5148f8b13f209bc31c82c10eaa1dec2ca41d7941a015c10c835913f2075c0fd848b145e0f7c4dd41d786b227e41e583831a0e07ec3ba8a2f0ec215d414d821713c20be41718a2d03ae3fa214dc35913f20f2c68387750e4e0a6c4dd435987960f9400589bb06b21022245c3cb0b2a0d663ba87270537))) (q (ReplayFast.packedGroup 6 0x38e26d81970a76150c755849f13b5023e0ab8f8b08061ddc3bc8717039a04dc00f8209035614ec2a182f900ea27d44fe84cf086a114424d40739f1610040cb841308061ddc07f807313fe05cc4f340739f1610040cb841308061dd4657807302ae058c0f289ab13f6032c19c40739f1610040cb841308061dd43b080730ef21c5c2a0808f003e06b40d7804f10aa269c4e681350262036c33d84d7063a35a206ec0030af204547c581cd00820f2c4fc89bb070209bc07185270eea1ddc3bc8caf0ec21d2c38b80dd03ca28b482e8d3f1ace046c51784db0ada36cc3058f690c5a148c772411b896e1f8409782f7083d04560018425000615e4020811b07ee07341e5811507b60c0c32c8f970ada05ec6d8818b0306139482e8c9f0c3e1cec00e8f69027a17b440283a2827b0f6c2bc81cd0cb23e5c2b68db10316060c272905d07ee185c33683030eee1d2c1c78fbe822b0e3409e83a707c621144d381370afa0e8c4e180a9015e1dd43bb877908b21e643ad8717138227141918541003e055c0b0815b03ca14740658114827b0e34201813d1aea116406582d0827b0e3420187790e2e1dd43cd8caf069204f442a89a713ce278c13785410c720ce406d82bd0196037c0f28157035a04d409884d70e8236dc287413d871a100c3bb87790e2e1dd43cc8caf069204dc0f78209015202bc1d581f305f605644e28a35146e0ce406581e502ae061c00f81ab0a763d0c03a84cf027905660ac8541003d05660ab816103ca135c28e80cb0e8205fc4e0854102b219cc285847282ff364c15d8637044d046e1e5811b137603b46ba8a2f039a07940ab838d0a820e8c51687770ef21d2c38b86e9003e06b435089e1025e22841ed83030cb234fc136841e82370f8c1c687cf145a1dd43bb877908b232bc3a58717145e150406e81e502ae007c0d689e1025e0c0c82e86571a7d037606583391451000e020800301ba046a0b9c13705f2082208dc1970796046c0b9810b0bf206441748b3682e73e44392411b832e100414040e393c2192c4fc813710f20be408d40dd800601041e580dd01c605cc31a896e82e70f9481b83e507b61dd4393824081c7259c7e28a2f0d0e187206ec197079603fc1c680dd103e25244b583a312de1dec3df80e312e215d4189868709b618bc31d863d0a8e407c4b040e387461de438b87770eb61dd43cc857d015e02a409b82b30a82007c0ab816102b6147429086fd01c605cc1d38115064505ce1d1877707ea082417b81590ce63b0a0acc3a30eea1e643af81158c62132206ec3cb071a037434383e508061dd4393871a81bb0f2c0b983e5080607243ba80a9015e1c9c7a481dd03b628d451b889b01ba055c0ac851b0f06164c06585c90e761c7435b86b916f608f408a83650b5610ec2198b8282e70fd44b389e1026e0f941c388790eea1ddc393820903b628b47a482f702ae28bc2ba8d3906261a1c26d85ef0c2a3542001c041032e10041e580031f1605cc20984030ef61efc0bf893f12de417430b896b037718e4324417f9f1610040cb841308061dd43938d37091505ce0dd8173127e1a444a841739f1621e43ba87271a6e1cc208dc2090eed000e02083cb07f2000c181811b0aea0c4c343817b02e605fc10d896e82ff0f6c82e8c9f1aca171208dc401071a1a7c3bc87170ef61efc3bb874b0eea32bc393817f040224fc4b8896b12de0f8c137833920ba34fc0658617083e0b1c09780a502350806211874882ff259c36d8a2e800701040dd8387008206ec1fc8349079605fc281857506261a1c31780010d3e1dd43bb8727195e04dc2be80a9015e080440f893f12d60f8c137822f0672037c15e82fd05f6000a100c3e503b6086c104815709b60bdc1bb81cb8a721854685417f80820f2c0bf817283771c8c4a4417f8d3e05fc0dd87750ef61de409b80a5195e1efc38b81cb127e25c44b583e30672032c08dc29b0a820fec08d41cb8fde1d220e4c3cb037715f40bfc9490846279a0b9c967065626ea0aac391027e17c4450413f87b60ff433581c8827b10d4767412587fa041c1d8823d06ee1cec11b410787fa327c3a6830b06d5012e1ff857906f2072c65382110f66354c025408f9f1610041b88eb70eea32bc3b08073067227144d58e85134d01ce51a89fb1d0a278a020c073080205dc1e5817f0dc610940838f9112a23ed4020810b064225c2020c4251f2240dc3bb8fb512a2252417c820912de04bc02089710a920592020c9491f6a25447c8867b024a0c740ab8961011e133c1278553086a3dc4165865d0081041e039840102ee05fc371810707b60e4418182e9011a187477387bb0e99041e0bf80730dc61094200817712920e244b7813d01ce03ac09f815502e6006c21e810704523fcc088840f03762db2083c6250e76041c174839701e2080209ec07302fe1b8c2128949071204f211bcb7b069e0914334863d02dd08b62bc861f0c4a1cec08a8db501e21a9c6fa417f80e608b411b829502fe203c4b7417f80e608b411b8295047e3e2c039840102ee0f2c0bf423791fe23c41f190370ef61efc11b89290c720a4c496428d9ece0da43224237925a116411b422d80e610040bb83cb051a08b416e8f8b065a36346d880cb01ca40dc0798775195e0cf43368bfa867b3e2c152432d9f1625c44a88fb5064319ec18e896118aa) (q (ReplayFast.packedGroup 6 0x20f47cb8db102f615b40c5818309ca417464f861f0e7600747b485ed0b89014603d805101b202746c640d980f6014400189d5084a000c1e6807b136609bc4d98d8d1fa2284406589ed0c720be41f38e2e80a3184c001891913aa0e2c03d80510742037c0768d75142e150450a8a0d01b2284206fc051000624644ea807b026e26cc1d0838b142218e46d88ed303c6055c50b8541035a414c38940d9826e07940ab8187030606b405987130f36143c224844b140e02442678435093a096c06e405180f610940284099826e150425b867b010f1bc43894051800624644ea807b1366021c09b826f07160f3402889ed05f20f9c2068209142a0c8c38a87530cba12dc50b904b1422281c19c854301960e62028c07b07fe15e4001891913aa04dc4d9838b1b1a36c45b68b1d204a3b4c0c1805102fa28440bd8111021a053c022863904522e3c3128df11aca099a03dc0990006262c03d839b013225ec03d8003131624dc7518395130601840de89a08133026406c807b00060e6c4ad409981b201ec04c8197193a05dc00182e9073a32741ed83fd142a19b40a383471e9a05441de83bf01ce03ac32a40d980f6000c06c895b07ae25241cf82f316da05b41bf895081b301ec04c8e51032e000c0bb89d501be27b40308a17142a152426d823b0aea063427c867f0cca036206fc19702ee0e5c130409980f6169404c40dd8122133c08e4099800602644d9407b800601ec06e898b0da234fc4cf40dd80f603743688d3f12de01ec06e86d11a7e396410d40dd81ba01ec001891912b627b40ae80df136628340858a170a821b5a06fc0030132256a06ec07b07b61a5c03d800312b6021c508872f1366036e30e838f0e7604fc45040878006283203dc00300f6262c49b88f912f6094432e86991306037c69b407b800601ec04389d5129224244e681bd04a2279c3a7865d0e561ba430d4087842a06f4128865d010e23c44a88137090e0c9c39a408784a219740de808701c6036c06e40e386b227fc06fc7290eb6121a06ec9fb00c228d2043c92f00c2243a03dc00300f61a644ea407b80f6000c34c83cd1232256c09b8099136628441c580db142e15d418986870c7618f404380dd02ae3a6c0d683a7142a1c5438c84db0e421d6c3df854703a60c7c503828b1fed0376343857507f208ac1bb83b1020e285206dc38b026e0f340af85410c2206b41d387130e2a1c64393879b0e421d6c3df8ee90a22143c0e9831f0646130c145868b0c8d02663978a10810f150c5038489142901ee4cc805713c201ec4b3808706fa27e2043c3d113f20fa469b81730e5101ee00186991419012e1e482030eea1ddc3bc87610eb61c5c025407387c21232018c237069e187c312866501e205ba001c031084a000a025c4870ee60106346801e8007000c020803113320f2c49b898307c2188c68389a1091a1dd447c872702ce267a020c03100062664020899d01da35d44d0888b11f207940ab818703061504059899f045a4174114897b099e007c4c8871308960a3a020c003126e00c44cc83cb008225ec0aa810b11f23f144d0404180062664018893707ca0f2c1c4840705c61dd40ab872703ba032c4cf804111f23f144d085750d0e136c0e581248083000c4cc8031079624dc1c4816905c500c60018041130625d41f18999079600c447c838108061dd43bb877b0ec21d6c3df899f009625ec82e861703762672025c3e305f2121c3f0865d1342412c4c88361133900c602080311f760ffc2bc8003130625d41f1899907960a546c68db1204a26844ce80cb01ca055c0b8863901e602cc043867b00e625ec0a1804b0ea101ce4d0867b06f61dcc3b287790f9d00c60018041079624dc4c18975070600c2020c003133225d41f183cb008223e4039897b07b60e3420287750ef6267c39387bf20ba267469a8361126e264441e84cf086a3e5c04c84ba80e70f8c41b8387026e21e43ba87770ef61de44cf8727195e1c843df871703a602945be893708b226844ce854106c218e400f81b11322055c0b0815b004a133c21a81e50982032c30b82c104ee084c1d5827505b21bac2d0404192ea0f8c1e58fd1126e075c204403184322672001c003084a037400183ff0af204547c58041032e0f2c20080730826100c3ba8caf006201ec1ed81cd0196039407482a520ba349c7cb84ab0962023c32a407b8802065c20983ff0af207340f28189030a02cc03d905d1a4e1294255808f08f101ee0f281571f16140c20187790e2e1dec3df8775195e073407f89fd138628cc44a826f0c720ce41b082bd01b6037c511821f099e114404880e3026a04c426b86f50f1a01ec2278aaa81c737840d580af06661bd43b582ff09ad00c61e580311b61023e3368149087a33a2018c401032e104c1ed83d507fe07340cb84df0326055c7c584030ef21ba438b877b0f7e1ddc3a587750ec232bc1ed830f011e417430b861f05060f0c32a82f7009a00c44e281bb146900c67c585410fc206b44d5886113f604d4098826f0c72364c14680db0061023e7c589fd138628dc137811b0c361974450407381ba04547c580030082065c1e584010826100c3ba8caf00e6038c0658309011e36c2071cf8b08061de4374871707fe15e40e681e502ae023c4f28d270946129423c8089087a038c0d6812f20a233dc4ed865d059d) (ReplayFast.packedGroup 6 0xd43d980bd03ce0bac6c68db103060e847dd82690122043c2af8f4318910126768867109c219447b4400d8006002c05d862b198201e40cb830d00060bbc6658003001602ec31582ef0556083c20c827b04fa0ee41de80bd07ba335c25080bf001a00d41188de906ee094c5288118801b19c40bd85651d1212fc26784448017002c00184c70019002e0018079032e002c00686ab07fe15e4177820b07ba40940248cc1055201a4307881480933634072857905de082c31086270d4e129c40a87e308aa1be40a980890b52343c7b4400d801a0a64001400d801601240068079032e000c172827907ba0ff410b8413032217e40358a411eda3e242d7406b8322169a006c003001a01bc035896680df0f74359406b8006002c024800d1a7e1abc177862100de199c035809d03523bdc1dc8d651be201ec664409d856e2852006c96700060bbc005820b00f2065c1ee80b30cda41740068345076e0ef41838305199216a473d80690466020c13287b30bfa158c2af866e801b000c177800b01664174521866d00f2065c0248413041604bc0a4814101720ca406f80b1053a01a40ef80830d821afc35d8d730b5208cc13285e70bfa027476b800d16ba26ea04ec1970826027206fc00b025e000c1778a4300f23324307864d013902e682e866d05de07ac3c78069060e020c2d482331d1502ce03c81970092104c00182ef0016082c1ee80b30d4e0cbc333866b19823d2c15480b7078227e43ae815d01720cdc06f807b0f6617f42ba85611f961b1a06fc2330f6235bc2b18575025902ce03c81970092000c177800b041601bc39b859f201227e203dc00305de002c1058079032e099408980910ac201ea037c00305de002c105804900f2065c1ee86210c4e02cc06f81910b3e15d40a98493068a16a41db830500de1ecc811826481bf01e40cb80df0ab62cfc2a08a3681bf2d0c00186270c42002c03c819702a6124c00085a90d1a1a2c59f8b410bfa158205cc3dd0172167c59c40b3809201e40ae89f88093002c1fc8003013201241e086608093000c5218048813b28bc0d3861107d626ca012c1931b35002e0018299141a009400589f913c200941fe800305ca09e404e80ed03ca0b5c0ab821d057d027617c83e1004a0ff403c8197061a000c172827910f2259c19287748017002c0014025941a009404e80b281b3183c2b640b380f227341c0819700060e841778b6c813b009403c8f8b013a259c06c81cd032e0e8400180df09b635fc3078137039a0ffc00181df05ee15e403c8387078e065c1ee85a10cba1ad42ee8db1000e366c05940df80f20e1c6d88079032e064c6cd8137016702cc00140d980f20e1c0cb83a10006053c09b80b385de2caa04ec079070e0272012ca0d00f2065c18680b3110e28a44f089bb12ce18e409b83e30afa0e8c3ba8779145a32bc3cc871708b228bc2a0801f0362055c0b0815b004a079406584cb058209dc226850b04ea1bac3af40b380f2065c1868a0d013b075451489e113760f1c10c408f87720ef41cb836c80f3023c03c8003017618ac05386d11232330400183dd0c5602ec25080a70da226cc04e89ed07ce335c32e837113aa0f3c17c809908320aac13681fd07590276001862b0176029c3688cd701321064155827d0b9a02fc50a8035072e08c46f4409985de000a047c003053205da03cc09d0132023c05980030c5602ec6608d8d1b6205c422a857900060ffc812829507ba18ac05d84a119ae07347138fef01b23b4403c81110179036631f867881670f2c001840107ba18ac05d84a1125223fc20987cf0ef61efc1b0891b099e380421a892c813b0264047800307ba02ec31584a1079602744a8896b127e037c2ca409d80060f7405d862b094202741e5800307ba02ec31584a101b226ac376838307be0b8c0ab89c30aea02ca06cc003017618ac66083cb000610041ee80bb0c56128466b865d1f2203641b885751dda08643ba872703b628cc0ab80b381fa36ba04cc099011e000c31580bb08023f4400588ff079602cc3e78cc1061902ce0018fd1001623fc1f1862b017615e40bd892919ae0fdc0e687750ef632bc3df83611236133c70084bd0b9610d421b84a5094619c46ed80f7017e0c0c13686de8133000c059808f19ae000c0058099013a23c204cc31305860d4c04c40b3811e000c005862b079602cc49f896b07c6102406fc77b0f7e0d8414d89611c0210d44b740b38006002c66b865d0c5602ec06f8cc1138a0f9405d83cb134e0e2434f82e30eea1de439386e903ba142406585fb016626da06fc00319ae197431580bb1982036606c80dd9a6a038439687270eaa1dd431c83a481b302ec1e58a3513c60e2438382e301f61de406586e90a1217ec51080b385de037204ec3e5079624a447f8fc71a6902667688dd70c7d023e2008176810f058c04c407b9f962eba03cc0b30451014609b80870359000e02880030c26262a028c6130006014403d807907a20f6c0e682950af20ffc2128fd11b1a284450b89b313da032c31c867b04de0f9c000840b1eea0a241e140798006014403d81cd0af20ffc1e884251b1a36c481289b301ca09bc506809d01b2061403c8a150166417469384ab011d03664d989ed07ce0ffc48c83db039a285c50a905d0c3e036417b86a881b31f843708762813b0ffc2bc83db039a)))) (q (q (ReplayFast.packedGroup 6 0xff400a8571011e0f2c36784210d961b2449885e90c76263c723824511e601cc016873b1319023e00a86cf0971005600188dd002a1004059808f015a288424a8ccd1fda2582047c991000607641e388dd011e26dc21487750f3238c4510408f943e18ac66b8b7b0b72288a037c5170ab901ae0568994808f011c02b404b9a520244079402d93ea1b3c01689f50ae239544f7402d805a27a401789f4808315cc0e68cff0252054468686d50b0e14642558110805b27d4367802d12fe029c4f7402d919227d402080ad0096272475f857d074627cc48687751ea21c9c016894c809734fc4f940418d9e27d2016cf8f13e1008e01c800311b9007e00a801d805a06f400e801f02e6231200fc0ab003e22bc01683f3003a008c1bc88e7083604ec2db872f1169008e00f88af005a00741eb8061119a38e40118357114d00b600e801f115e2364074802d01560f2c5ca842303f6229c1cb88cc805b23641e5801f115e0f94074801d080e1dd439388e71a7223341e58d3500e622ec453835d07fa18ec0d486fb11d5007600f88af0da2236407483e50796010400e86d1003e22bc47588c501d2236401680cf0216238a016c8c507ca0f2c20387750e4e2bfc0f488a7036a233200ec6d101d2007c45788d907ca0f2c20387770eb61c84475801d119a07ec17c80cf005a22ec471804b059a074c18f865d19ae1b8414388b4809704bc09b81650a92229a016c3e5079600b200ec6d101d2007c45788d907ca0f2c00e8041917600b679288e6803b1b44074801f115e23641f283cb080e23ac3ba8727003a02ac57f81db03ba023c453401d86261a1c2ba812d06a618ec00e88a7006a07bc47180a50c4a412c2ea4023917604ec727401f804622d4020801f005a008c45a804107ee15e447588e30c5601aa011c01f082a03a4142900d008210540258ed301d2007c45380ab0a822e242af845d0ab636c46c68349056603bc473806f004610e45c28b83089a10b45b6878305921cfc1118b5e80973f44020c41511b223341f0801f01d236c40ab809d114e23ac64b87750eee1de43b0875b0e2e012c06188c509de010424340c3878a34c2025c8d91b62055c4758d8d07fe22d402588c516da0f6c33682f5068e030a04ec01f082a233414a80ab0cf636c40ab88d907c203a404e88d9192a233204ec7750ec23a141ad88c505ee3d34475401f803e233420a8115073a23ac09a817102ee1adc000867b013a033a0bbc11502e734fc475417191ba18bc46c88eb119a22643bd87bf0bf63b1c32141359b62055c45388d9119a0f841e580e91ed219cc44c87790e2e04d420b88dd09ee150c242859d035d04d64668db102ae03a47b4867311b20f8444c87750ec20d6c18087790dd21c5c45383cb055e23ac187845d013a02ac2a0861b096e12140d781350b5a014c331409d813a238a08ac415003e0e8414a88d9119a231444c87750ec20454055401f882a23641cb838f114e231476980ab0a8236c40ab801f0e2e1de436e406b80d63dfa0b7c1f709c632c2050c0a1078505b609b80ad163615ac567416b9676066458f41698bb637720b3c0ad130d057621f871f1c89056680f8588805737b4015844482ab2d040cc8b22808f011c0aa8199034a2cfa0aaca79033a29aa073cd9f1bde219a00ec0e7003903661e080d882a70e2c30841118ae6111c08882b509a905462b9842e8293390c0554147821e36320a1ceb509a2015a09ec13d000504461f883310ae6333c0888446827b04f43678e491b1a0ffc2b981cd1db61b2c7b98585072618241ec41418ae610c209ec13d020e04fe73f8eb509a6157209ec3ff1c9215cc0e68ed30d9e1b9473f40c3839a0b1480e80c2827700bc17982e7007222ea079cd2914d6068c58c40e9827603a409e891881d303cc074801511c503a6074813f028203cc00a88af01b622ec06e88e681e700e407941419fa204fe1b8813f002a236209fc37107060054466413d914e0e2400a890882770e341c589d5002a000c1c688d88263124401e844482032ef42838ba681ef136c2b7833f05461bec2b6860b052e054c08088670bd61bda077c0ef01ed04b63418d62824b152c2b78d04823b0ff4716411b8006046c75a8e7f09a21544515411b80060b8408d8e7700aa258c1c4825513ee1b3c1cb8b948237015473b89dc822f14145938000822b36c433d8316821b0f74001831907ba1b3c35986b10c423b440108db310cd041e170800281fb39fc00140fb896a3892079c8c507122362059ca070712276a047c0cb02ae0fd411580b3011e08d2076c3e31e463f7a074c03911b1039e01a8df4812f0e3407d406b80d6025c0b5402d805a0c44115811681cb2af481040e3872615b206fc72f13d502fe6698d1300db01b408c40b98172103a05ac59906bd01ae05a806a817b073c18a40bb8d9e078205cc1d10ada129420740b3872e3b02014c0290275028e0008b3d0a162e8a04ed04b066e414204cc7d303f21f343f38aae8123066c0cf406f80e201ba03dc27f014501e63a3850080df06fc6e58f6880d709ec0514069879610a2024c50b175900fe01f803b0231011e5908b19034229a2006c0470885002e0038f268007000c005859b0006002c05d862b1982000c0058cd7017618ac04c82ab0b9a106413d827d001a15e41ff83dd094201e40cb830d0092) (q (ReplayFast.packedGroup 6 0x180465985bd18221a34609803f15ca1adc064403f8bce32cc608868d182618042de8c0d1c1a2964124802301b200fc08680571f9624ac256852514950436586839d0d6e303c16d85db00b20ae430187470a6e269201fc52b0bce18042c88cb30ace00fc02b83971b7a1a2201fc03f1949034600a8dbb1829032673786f50de6347439f820500b230f203fc03d0886163422b4069800a111201cc5f70cee1a8a019c0d112660ffc03f838d133200cc03487790dd21c5c3ba879b08021b3c04c80c91b6a25e43398137132a390c067854100721a8c28681b102ae02f40f2854f05a630e2068c07f071a00cc06888b080ff01fc1c18389130225e4083c3f9013101fe01988b100fe24cc068c0d1132501fe02b84010066266403487750ec20ffc72d82951b62260406781571d0a02644bc406993320e8c1c6838300ae260472d83cb0ed224ca019c0690066015a034c07f00d225ca03fc07f07fa026203fc99900fe39fa034c03300ae01a4083893280d301a43ba87271a6a264a019c3cb00660e3408689950ef61efc1e58999022224cc0a0899301863262088c3e3071a3c944c94033932a26644b9813d12663f144cb85450d9e18cc019410d9dda04f449940e38a6a344204fc579013d036e06d80e312ad036e4b1896f0796040c086893502221f0c377852d0746341c49d8389129e036c4a241118d9e030c20840e3805e25ba04fcdb1019236d46c6809f01c501fe2a6811a80671b3c019811d01e201fc32886ac821f2094675410d899a3ad2085c10b174e2ef40588b9c8217042c05b80ef172d042e5d280b31735040660480b7180903de0808b40802b11b400a40f388de0052077c46b002903a629f801481b314f400a40bd88d2005205cc467002902de2328014816b118c00a40b388c20052058c45f0029029e238801480c7152403140a58d9e03da02cc05902d1027e294812a813b1704098401f9d2a007a04cc577003d02462a78dff209d020e1d786b080ef00bc06740198d660064356406389b614d46d681750171017608b8d8280970bc42b6404580ee005201fc4ad1a4d00ee1c688d0802f000c73f80030166134c01f801708ae16342cc8cd305de044c52184d107ba160428a85450d62183c6648670802f00fc04683dd0166000c07e85810d6215ec01f811309a20bbc00b84f50075005e1ee80030166134401f811301fa15ec2c086b10d661884053805709a6012c1778a43021e005402e84e91c9a151406c84a701d2005c022808300c607da041c0030166134c061405d87ba000c05984d1007e044c07e857b0b021ac43598621014e134c00a855d00ba17ec02b808300c72c8c0cd8b4080bb000c05984d107ba03f42c086b30c4215ec05e803f00c601748114083817a0244074827b0112020c00d409182de0052031c0b3028e00fa01dc03b0149012e01e8090808b018c80d87c9031d00fe0018e7f007e011400180b309a20bbc1ee85810af61acc35886211486027c2b68e4d1a8a358427281270386012c02b403f808a000c05984d105de0f742b780fd0b0215342a286b30d62015c3108a43017a027c28c804b0e7a053405b803f054e0ee43ec404580060f7474080030ae2026201fc2ef008a027401f409981de02c404c866d016a000c05984d309a20bbc1ee80d90c1a13ec07986210d4e290c723856d094e001c00b814a81e7000c1ee8e748163000c05984d105de0f7431385cd0d660aa42bf80d88133000c05984d307ba13440ae80b5016215bc04c8ed1066e03cc082c3d30029026600a860108a60262058c0030166134407780b501b204142b68585000602cc26882ef07ba1a9c15682a901620cd46eb84a6820b0bbc52140f39c76011e0e2804681df000c1ee8e750ac602d400186a70b0902d600180b309a20bbc1ee85810af61acc3108a43013e02d42b6409f8a3e129c04f8118816b000c059858107ba1acc17784d309d2194c08685a9066a02d4314855d0a2e343c75340e985de044c6af40c38bf60052059ceb50005029e1778a430932095c0448083054e35bc30780bd1c9a1572052c14f10e60364664409d85de02dc690800a81231f447228442803f000c00f408f802a13c45d0408795460052039c5c7091d013e2258014807315042d84031884e12ca016c0390039008e2a18015802a008c50080150046281c73f80150046281c0278545140a154448886cf1a7e273c05389850ae23954467808702da00b401882f4809f00540118a02806b04dc0a94023805e008a00ac0150d9e15c4027813d006a39544da895d01ba2862027c0150d9e01cc1ee86b10cba017401680a7009e14ec20083830ebe19ec0678545143501ce00a86cf006a10047bb404f9cfe005201ac073006a0244056801507fa023c1f28577009e0b7c4ec404f87fa00542b886cf0d9618bc01a8073012202b404783e5079207bc1c48eb70eea1ddc3bd87270e421c143df8f8f03a60424082887b027204cc02780cd02b102461fe80150ae2023c1f280730d9e15dc36586c9117e18bc2f4863b0e161dec3df864908b6236a01ac091002a134450d83fd002a15c436786cb0c761b242f4809109a215dc4eb8073011e0f241428e47048a00d402b8f0d070e35e42118a1c81233ad400a408f802a023c1fe85710d9e15dc36586c9128618bc2f4863b0712257c17683a280e7) (ReplayFast.packedGroup 6 0xbe017801c814302b44c9408191be038445b4079984a02cc60a405f809e31f202dc12b18d6043c560403f98120d9c60c4037806e160401f404b8142012a02cc0b9016e02c45378b770f722dba029c5e3009b000c300403f98be32240598c74806f00dc0a58165016e316201bcc69191e02cc63f4003819217042ff80031a16092c12381768027054c5cc4003904a170c0648b57000617042de85bf0bfe16340098c4b18be322c5f680371c2a1ccc39f803f08ae368c55a8b151ada016435b8bcc807f000c06485bd0026312c2df8c8b0b862d5c2e08c5f006e3854399873f0bfe00fc12e818a8027209406480030b8617042df85ff0026371435b82b3009a016c029817e80b72fdc6218c4704ba041a029c05300b609740bd80d10e660d342ef8fb280b71a3c6174053985a09740ae404d8026371415988250d6e170c0648b57000617042df85ff0b1a16ac22b8ca51a2238640ac8503009a061c02d87410e8634743b8820700a6313c5a58c510bbe193c1aa867c80b7088411285df18a20d2c5a840138b8603245ab80030b8216fc2ff858d0b56004c22b8da31c32056402d805f00f201645888b1718ae2bca03ccbe517de2a1400a8beb1b3e061202cc059156e31346b68015191a367c643405f97ce318402c8b1280b71d0468e820703061d0468e820700a6313c5f28a9d189a2c445a580150c060ae402d8c491b3e3142029c31b176d004e2e18b57000617042df85ff00261d0468e817b04ba05f46034013800617042ff818b04ba004c02981348027004c542405380f2017c5558c7700a635b42ed822701a2381c1a48189169d017e03c805f0f5636dc040834901a21edc2918a6d016a2d320c5cbf7180e2f8460b80b100be1eac6db8c2701022d241a48c2f0313148c3db418797ca2fbc0c2c68f17e1060e6728c4282ef05dc603417f97c2004c12e8a8482fb00dc5fb8e15185905ee5ab815902ba385409acc43188e041e05a8a9c819316fc2de80c9020e04d20bac1b919763822095c12b0172005462d412b956202c4554410f816a320207fcbf317ea02c45fc40c981fe17fc2de810f09b101e603c8c5d154202e4629407980f2005405a8c7080f32aac0588ab2807f05d462f401397ce02d45f440038492096c12f85c30b8216f42df85ff0b562d4c0018c07185a03246138be1151a05dc2408b491856301c0f68d9f185e193c2ef82430026186403c40038006170c2ff825b007e2dd2001c5ff02561604001412b8bfe16fc2de817b025637146cf8ea7194904ae706824904b604ac35a417b84b6097c2e085ff02f616040a0417b8bfe000e00184d8826304c460c4177951a02d460b417598ea02d455a415394ee02d45d1413d90ce04746e2410f8b7e041e36786ac80ab04ec2c0810a8033015400c40838d9e15c406183a30ef21ba435186a50ce6197404186c88033043c177801905e62624507813d12b21cbc17489b08033000c36780191d62000a00cc0030a960064083825b02a6030c06f4153800616045ca41078006152c083813f81862ec2083c0030b02054206fcb8704b62ec200cc019027a0bcc177838d07160ba406f894112ee268c39789d081bf0ba40838019070a0bcc1c689a905de25f409e80df1295043e00c850302ea057c00186cf0032065c09e8e7f027e2d1c2a78191032a043c0a9417580061b3c2b88055027a0bcc72a8952827f00640cb813f0005015600c838d00061b3c5ca825b02a5007e336801e8033000c02a801882df29345238015024d057663c8ab9016a318a00cc00300ae05740b781950d0215c44258e4705d237646e2801882bb000c02b80fd0aa21534174800305de3ad4367815c82e737bc72b86cc82e3030c5618c8f0172320a0aec57b02ba0ebc1da86e482bb057435986b11b663a5c333868910cd05be367800282db37146a4416982d22afc55380ef158505a60b48c69014e31b20b4c0f3002a323a050c0a10ad905960a58c6c82bb16642c68d67003105665ab8b07006e2a820a9ceb50d9e134c0a8c0c31795045e08b8a76824f29ec0938a78829f2b6456980ef15b5053606180d90d45052e07780b11905051e06c80c31865050660a8c25016a2a6a09dcba3173202cc5d84139805e00b6001802c826b000c00e4133895213b2098ca8f016a3022096c0b901622a22080c101016603bc60c412b875e370a094cac501de2aa2093c0ef14e5046e0008edf0d2a1a4c5de40d198ca31ec05a8aba8137026c0684117976203cc5cc410d821a29cc53d80b314e90456367811c8223030c0278ba6821b04345ce80b5174d043605e80f3172d034625684a681932a3400a8c06807f2d4c0f6803f04be0924068810d022202e400a8c2301922f7c60285df1c363bbc6128ae7183e1a9c60e8bdb0b6a08143018e8f0e6619d4279411181a22a0c5458a9903ea1a345448a9b152e386c7778a63152a04443538a928223178402f81ed0b6a081430187330e7e176433a8226821b03442f2810d151602c46ce8a88821b179405c80151b3a3012068ca8d0172305a064cc210d1a308a01fc5e716a6097c124803f150636ec54480370b762a347068a670c0216f42df8a93152e1a3454c8a9b01921adc54a40c983da176c02c86030e821d1c29b8dc6807f092400a803f1b762f7201fc0d1002a179c0118b5303da36ec6038e0d161a))) (q (ReplayFast.packedGroup 6 0xec05f87e50b2e0d0c32640058016043c00c80050b1a17042e3803b00b2034401040058016005400c8119001e041c087800d0886001c004800514860194326803700b501961a18dd51d8a165c03280d1009a00860108c3e80cb26b4659805880b7041c023800f01fe063c091812901b90166042811b02e100de0a48d588017043c0298067002a006408c8107021e002c16a82651a3e00da005c067002a006408c8107021e371401b8d1f0886343c002805b001500de0878019010d003e0078037009701dc068810f020e00645b8805900322dd201bc01500321ce47068118801f003c0948bca801f043c083800f087e006401b8129002e00ec03c4037806e043c00c804b00ce01e2025c10f003203440338100806f043c00c8037004219040688c0f01de30d201bc10f003230fc068803702d201fc61a402198761904620400f8b1e1634052800f015204f436583af004100460118088801f003c068806700e1003e00c810f1b8a01b40758107001e2d8c09e801107fa02942c88015010201c408c8065077a0ecc1e0804b0a2e1392040cd0b1bde0b5c1e08dbc80db043c029848300e20344036808e80e301b40878053021501b608780ba80cf0054087806c80b7048c132826b0472342201fca4d016e292201dc015021e019a00ac10f002a052401f8113029600ec65280c900b500ee00a80c9029200ea020c127011603cc0538b9a807700fc089810f0076010464880f318d5005608780150136165c0ae80d1009a00fc089810f00872f2c0218a80802b0054087807101a202d2038c10f009a00642f3803f0226020200ac0710ad200fc089810f002a0344086851501cd005601f8113021e006400a40718ada01c41dd803f0226043c059816e80e315b40688a56808703cc5d0403f820e043c00c87af1c4a347c0218dbf0b1e026c01f814909ce15b41da83c100e23c7a01fce1b021e041c71280190f5e163c04d858d022600fa038c2a9018d00fe01f8a5d152230cc05c8071183500fe215803f151e28ec05b8a8b00e334441b38071029636f46d6403f814e02f452d803f1832052c6de80e2823718bc61a8641183602e454840ff826a057207dccbb1a95022e0458126815303440ae40158152302c61980151521022e5de8015173902165e28bbf014e29f203ec5e502f500f600d84490072052c0c3803d09b6174c298807b02f100f601e801b089200e403e825f005e097400080ff0d2a2dd203ec039007a006c224810a807b006c224814b007200f404e8e8701ba01f430282590d6e09c203ec039007a32c404e869a80f7052c13985290339006e0a5803901ba047c042811b00fa024c0458039011a058404e8cb10036096434d401b829600e404682950116021408d809300fa058404e84411d0e11142c6845702da03ec25484eb003603e406e85cf03421adc16a860504c5006e00d833b00f60bd46e281a082c305640b084db09aa12a40c441a1983e306c3208c1c8237068404981a31c8200e40d2809308ae046c150839d1da1069604980390296136c27d81b303fd068e0d080930072042a0d0c093000618042f3802f0072097c12e8c1900021a545c2419f8bce0132015c5c1005506760e88cd88337052c026802f0a5d0456026802f0a6501fe077807e805b0454016413d827a00b201bc0370059015602a802c832f34ec01641959b0a00b2081c10300590246048802c824b049401640e781ce00b2015c02b0059064e158802c831b398c016411d823a00b20c5c42100590626525802c830f168c0164185867e00b20c1c86700590606126802c82ff0c6401640bb817600b20becd05005905ee766802c82f316cc01641779e5200b20b6c583005905963ab802c82c3390c016415d9cfe00b20adcd8b005905666f6802c82a735dc016414d9b3200b20a5c56f005905262bd802c8287151401641358aa200b2098c54f005904b62a5802c8257155401641298d9e00b2091c5730059047e369802c821f134c016410789a200b2078c4cd005903862c3802c81bb161401640d18b0200b2064c57f005902be05b8bb0815302a460480f3151d02a605380ef1511005e00b8d6680ff00b4268801908fe01fc6068641181d02962b8802c8113050c01640839d6a00b2036c5eb00cf344400c806700d902060988081025a3012040c131025a0054545407780322e02028c01901120322020c0a7002a31ba01dc129158100d601a80398a9a00b201ac29f0302342c34381f0805f000c675401d803a00bc468401d803a230401c88ab01320ff445b80dd11bd0076470801d007222ac01788d107ca13143ba877b0e4e1efc2b886cf006a015c05280ab00c20774465819510961a1431786490c2e020431d8244806b00743678035029100e601c88d10082007201cc3ff003a00e421088b080730ffc01c8099118100e601c83ff003a1b3c716867302f2015c38587790dd20e2400e86cf07921fac0f78137015202bc4708e4300ee1504028815b029a1df40b0865a80730ffc200801d07520f8c1f088b71196396c02b803b02461b3c08a8d951a7219cc2f486810afa18bc31d807701e21b7405488e10a8201440ad87770ef21bbc12280830ebe05843a586e90c2e171c2a7865f1ece00e4303858b18d50326021811e816b02cc00183fd19d605b436240b380061072058c3ff0131) (q (ReplayFast.packedGroup 6 0x40058129000a013406d4005800a002c0258129006a1504008801d001a001c0988aec800f04a40c2809e800b00140118009000a001a006c0210066010a005c00700460022000c129005204e4094800b00022eec02680f11411002e094801500a2015a000c001003e025a004c0c31796030c5de80d1027d0016096815c800304e40008037010603c400281290099000601b800b0012000401384b5001a2bbc007801a801b002425a8003003600f40064001802a002c0048037001e000425480130046005c56c8a4d0c9a00844cd40138016002400084a9006e003c47b8021147a2b6449280d90c9a249a000c00b001200dc007800100363fcc061801311ee0084567825d029d004e011801703362ef2007c0d10051002e000803703aa056c001800f0092002c0ac813f00561f6c04e803f0049003e009804f0982003c018400182ba00a406886a7018604fc5db802f00021a3c06f8b728017034400180350076002c1e580471f8a23f400c802c80632b8c56b8057008a008c0688ad914f200c4577403780a6005401b83dd02fe015c1c683cb0252020c004804d008226f201bc1d507ba04e4094817f007200dc585405382520142005c5030006075448a804507de002c53b4051805203c40244019814a0062005c00b02e9003e050800e809f002c0724045808a003a026c0a50325011e736800e808303b4007403f801603d201bc0d3001d00d600580ce8063002c060402780162af2012c709001d0086056800e803f0354007401d8016031200bc00b019e03a400b401b820a00fc0204017801e002c02281d502be29e407d8b3e801f002c007801c80230ffc0c5400f801e0572006c0a519a60084059800b07fa0ffc17a800d004d003e00780a507fa0614016808301e200dc0598d9f0041003e005800f0206100417a81291701003e0078011002e006c052800b006a228c01183f90166030c69c8bbd01a22ec200dc125002f029400580ab001e004400b83f911a605f405280c3016603640b9805e802f002c055800f00220fe446988d5014a04c406180b302e6013c0108a5f0ab231ca008c0a502f61a14633811f07da06540b280f108a602cc1068021076a00da007c1390016006c055801f1152231c1f4800f0322228c0b18f490e561c5c01884b70a8219ec09788d5167e06bc00080171b3e00bc008401f8016231c00788a3070a0ffc00d80ab02c604a404c8b47117a0e8401281371661006e0ae800b02862352007c0a50016003c45483ff008e0a5465580f1015639c4059811111a5003e00588c7009a007c46a80a501e2030c01e8003003604540078a4f0266010200fc00b01562354005801f00c222f2026c00302b5012e0788082801f003c0e240478006054a021c00b02ce007201fc47d033d00ee001855c8073002c07c403789520524001855900de15b2014c0290bea0542014c04b1795009e013803b0041009e07e802101f601440674021821604ec068808e80330534061802f17610016002801d00320014062806b023e2b8a00cca09003201ac00280c5079600841d18ccd0eee1dec390870503a604244ca8885004e00dc187802903323c3c05880da8053032c01480db1f320252014c2e3019a04840144037803201ac0108ccd07461dec382810900ea0f2c3bb872103a604bc4ca80cb13ba1b6414880571372000c7cc80db05c6055c023402180420f6c1c1818113ed00864ee838914110066002801c801b024c010800d00060dd400c803d028e033a00cc0390042000c01b8018807306dc0074037801a1352010c00d06ea0084067803d16e6125c26a402180062dd404980d88033309c614869d17ed0056001815c801b03f4001c1290005001e094804a8007000c00c812b002a04ac0254003800604ac1b14003800e04ac0cf8003005e006409a800d00960344026400d800a00340094007803204ac01080d1006e010c0958006806f008406880190256005600a8a80804304ac09f40198372006200dc037028a052c0104015979602f45d6400f8126003c224801b19a5003e0078019011a0dd400a80c909aa00f4067805301ee017402a86b71e0200fc01c81c704b209c2029c08d002a135401e8375019e0064028c02f00b900e6254856d02663a8200ac01902da00e4017801480730dd4046801902da017406740198256023401c8cd3001e034400c813b005e01361ba80390146033a00cc0390256023400780d1038204d46d58073167a334c04e8375019e2ecc00c80010d6e035c5da40198a162ea2007c0931776003c0c6804d00a2006409a814900b2123c02987b680b306340178cd3011d014e23d83511b9e0672028c11d001d01365dd808d09a9003e046818d0032024c0cb8375019e003c049804b026a01443db804c80a3024c5dd804b029204d4425808f1b8a123a026c48f011d012e01780530305012605280e08027004c0cf8116802b334c00a403b80fa013201bc0390296175c21e802180f6018a00cc0a501b9005e0788090802b2e8c0578bae801f003c000401182d602f40aa400f80922d1a006c00500a21112005c0050105002600284d4800f00e409a81771a2616340344005801e0054083810f0032001402584490e7200ec05f847f0036005c0a180111869001600a810f003204640028007020a03440a04007801e0054083810f0032) (ReplayFast.packedGroup 0 0x2ba000c02980570272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24378 : (runProg 6 (evenMask 217) (s24378,get4 s24378 0) p24378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h46 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4079,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z904 u20 20),(R Z5708 u38 38),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1606,(R Z7640 u24 24),Z1606,Z1606⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z167 u20 20),(R Z4571 u48 48),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1083 93),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,(R Z7781 u64 64),Z1852,Z1852⟩,(R u127 Z3038 127)⟩,⟨⟨Z354,Z4979,Z354,Z354⟩,⟨(R u29 Z1267 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2188 u110 110),Z3393⟩,⟨⟨Z548,(R Z5445 u38 38),Z548,Z548⟩,⟨Z1419,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1419,Z1419⟩,Z2478,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4234 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z957 u20 20),(R (R Z5763 u48 48) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7657 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z239 65),Z4739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,(R Z6840 u40 40),Z1134,Z1134⟩,Z1870,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z5023 u38 38),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R (R Z7195 u16 16) u80 80),Z1329,Z1329⟩,Z2224,Z3452⟩,⟨⟨Z574,(R Z5494 u48 48),Z574,Z574⟩,⟨(R Z1462 u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2516 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4374,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R (R Z6234 u16 16) u80 80),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1760,(R (R Z7684 u24 24) u64 64),Z1760,Z1760⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z295 u78 78),(R Z4829 u38 38),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1172 u24 24),(R Z6868 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z1976 u110 110),(R u127 Z3247 127)⟩,⟨⟨Z495,Z5236,Z495,Z495⟩,⟨Z1356,(R (R Z7301 u16 16) u80 80),Z1356,Z1356⟩,(R u60 Z2252 60),Z3500⟩,⟨⟨Z611,(R (R Z5561 u48 48) u103 103),Z611,Z611⟩,⟨(R u93 Z1496 93),(R (R Z7471 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2551 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4493 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1036 84),(R (R Z6716 u16 16) u80 80),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1821,(R Z7744 u40 40),Z1821,Z1821⟩,(R u60 Z2961 60)⟩,⟨⟨Z320,(R (R Z4869 u38 38) u42 42),Z320,Z320⟩,⟨Z1200,(R (R Z6944 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2121 109),Z3323⟩,⟨⟨Z521,(R Z5272 u48 48),Z521,Z521⟩,⟨Z1389,(R (R Z7414 u16 16) u80 80),Z1389,Z1389⟩,(R Z2294 u124 124),Z3572⟩,⟨⟨Z768,(R (R Z5620 u38 38) u48 48),Z768,Z768⟩,⟨(R u29 Z1554 29),(R (R Z7570 u24 24) u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4102 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R (R Z5718 u38 38) u42 42),Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7645 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z4603 u38 38) u48 48),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1102,(R Z6819 u24 24),Z1102,Z1102⟩,⟨Z1856,(R Z7803 u40 40),Z1856,Z1856⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4986 u48 48),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1292 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2199,Z3399⟩,⟨⟨Z556,Z5458,Z556,Z556⟩,⟨(R u60 Z1426 60),(R (R Z7437 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2490 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R (R (R Z5791 u38 38) u48 48) u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7661 u24 24) u40 40),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2779⟩,⟨⟨(R u14 Z255 14),Z4773,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1143,(R Z6847 u64 64),Z1143,Z1143⟩,Z1951,(R u126 Z3199 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z5031 u48 48) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z7211,Z1336,Z1336⟩,Z2231,Z3462⟩,⟨⟨Z585,Z5521,Z585,Z585⟩,⟨(R u29 Z1474 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2521 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4403 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1024 84),(R (R Z6314 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1765,(R Z7705 u40 40),Z1765,Z1765⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,⟨⟨(R Z299 u78 78),Z4839,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1180,Z6907,Z1180,Z1180⟩,(R (R (R Z2001 u37 37) u40 40) u47 47),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z505,(R Z5242 u48 48),Z505,Z505⟩,⟨Z1360,(R (R Z7335 u24 24) u40 40),Z1360,Z1360⟩,Z2272,Z3527⟩,⟨⟨Z615,Z5588,Z615,Z615⟩,⟨(R u29 Z1502 29),(R (R Z7477 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2555 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4515,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1040 84),(R (R Z6749 u16 16) u80 80),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1828,Z7749,Z1828,Z1828⟩,(R u126 Z2989 126)⟩,⟨⟨Z331,(R Z4883 u42 42),Z331,Z331⟩,⟨(R u84 Z1233 84),(R Z7000 u64 64),(R u84 Z1233 84),(R u84 Z1233 84)⟩,Z2165,Z3333⟩,⟨⟨Z531,(R Z5286 u103 103),Z531,Z531⟩,⟨Z1400,(R (R Z7421 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2324 109),Z3578⟩,⟨⟨(R Z774 u80 80),Z5653,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R Z7597 u40 40),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2612 113),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z923 84),(R (R Z5727 u48 48) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1650,(R Z7649 u24 24),Z1650,Z1650⟩,(R u113 Z2720 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z4632 u48 48) u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1118 u24 24),(R Z6823 u24 24),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R Z7822 u64 64),Z1860,Z1860⟩,(R u60 Z3060 60)⟩,⟨⟨Z389,Z5002,Z389,Z389⟩,⟨Z1309,(R Z7120 u40 40),Z1309,Z1309⟩,(R (R Z2212 u41 41) u47 47),Z3424⟩,⟨⟨Z561,(R Z5468 u48 48),Z561,Z561⟩,⟨Z1442,(R (R Z7441 u16 16) u80 80),Z1442,Z1442⟩,(R u113 Z2508 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4335 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z971 84),(R (R Z5817 u42 42) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1736 u42 42),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u56 Z2790 56)⟩,⟨⟨Z276,(R Z4804 u38 38),Z276,Z276⟩,⟨Z1147,(R Z6855 u64 64),Z1147,Z1147⟩,Z1960,(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨(R u14 Z460 14),Z5212,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1343,(R Z7247 u64 64),Z1343,Z1343⟩,Z2237,Z3467⟩,⟨⟨(R Z591 u16 16),Z5536,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2526 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4438 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1028 84),(R (R Z6330 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1799,(R Z7710 u40 40),Z1799,Z1799⟩,(R u113 Z2921 113)⟩,⟨⟨Z307,(R Z4850 u38 38),Z307,Z307⟩,⟨Z1187,(R (R Z6935 u16 16) u80 80),Z1187,Z1187⟩,Z2071,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z509,(R Z5253 u48 48),Z509,Z509⟩,⟨Z1377,(R Z7375 u40 40),Z1377,Z1377⟩,Z2281,Z3536⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5600 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7484 u16 16) u80 80),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2575,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4531,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1050 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,(R Z7769 u40 40),Z1838,Z1838⟩,(R Z2996 u124 124)⟩,⟨⟨Z343,(R Z4932 u48 48),Z343,Z343⟩,⟨Z1241,(R (R Z7053 u16 16) u80 80),Z1241,Z1241⟩,Z2176,Z3341⟩,⟨⟨Z539,(R Z5298 u48 48),Z539,Z539⟩,⟨Z1409,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1409,Z1409⟩,(R u127 (R u109 Z2411 109) 127),Z3594⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5664 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R Z7610 u40 40),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2616 113),(R Z4031 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4211,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R (R Z5753 u38 38) u103 103),Z928,Z928⟩,⟨(R Z1656 u80 80),(R Z7653 u24 24),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u56 Z2738 56)⟩,⟨⟨(R u65 Z226 65),(R (R Z4656 u42 42) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R Z6827 u24 24),Z1124,Z1124⟩,Z1864,(R u60 Z3067 60)⟩,⟨⟨(R Z400 u80 80),(R Z5007 u48 48),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1321,(R (R Z7173 u16 16) u80 80),Z1321,Z1321⟩,Z2219,Z3436⟩,⟨⟨Z567,(R (R Z5476 u38 38) u48 48),Z567,Z567⟩,⟨(R u84 Z1450 84),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2512 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4350 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z988,(R (R Z5970 u16 16) u80 80),Z988,Z988⟩,⟨Z1753,(R (R Z7672 u24 24) u64 64),Z1753,Z1753⟩,(R u56 Z2797 56)⟩,⟨⟨Z286,Z4820,Z286,Z286⟩,⟨Z1167,(R Z6860 u40 40),Z1167,Z1167⟩,Z1969,(R u127 Z3243 127)⟩,⟨⟨(R u14 Z476 14),Z5224,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1352,(R (R Z7296 u16 16) u80 80),Z1352,Z1352⟩,Z2241,Z3493⟩,⟨⟨Z600,(R (R Z5552 u38 38) u42 42),Z600,Z600⟩,⟨(R u93 Z1490 93),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2531 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4451 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1032 84),(R Z6454 u24 24),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1815,Z7736,Z1815,Z1815⟩,(R u113 Z2934 113)⟩,⟨⟨Z315,(R Z4854 u48 48),Z315,Z315⟩,⟨Z1196,(R (R Z6939 u16 16) u80 80),Z1196,Z1196⟩,(R (R Z2081 u103 103) u120 120),Z3318⟩,⟨⟨Z513,Z5262,Z513,Z513⟩,⟨Z1382,(R (R Z7409 u16 16) u80 80),Z1382,Z1382⟩,Z2290,Z3563⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z5609 u103 103),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1531 93),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2587 49),Z3868⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4536 u48 48),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z7773 u40 40),Z1847,Z1847⟩,(R u60 Z3008 60)⟩,⟨⟨(R Z350 u103 103),(R Z4961 u48 48),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1255 29),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2183 u110 110),Z3357⟩,⟨⟨Z544,(R Z5434 u38 38),Z544,Z544⟩,⟨Z1413,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1413,Z1413⟩,(R u127 (R u109 Z2424 109) 127),Z3616⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5675 u38 38) u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7636 u24 24),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u60 (R u56 Z2639 56) 60),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4083,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z905 u20 20),(R Z5710 u42 42),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7642 u24 24) u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u84 Z173 84),(R Z4572 u48 48),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1091,(R Z6806 u24 24),Z1091,Z1091⟩,⟨Z1853,Z7782,Z1853,Z1853⟩,(R u127 Z3042 127)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4980,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2189,Z3394⟩,⟨⟨Z550,(R Z5449 u48 48),Z550,Z550⟩,⟨(R u60 Z1420 60),(R (R Z7434 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R Z2483 u80 80) u110 110),Z3632⟩⟩,⟨⟨⟨Z35,(R Z4235 u48 48),Z35,Z35⟩,⟨(R Z958 u20 20),(R (R Z5769 u42 42) u48 48),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7658 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2770⟩,⟨⟨Z244,Z4740,Z244,Z244⟩,⟨Z1135,Z6841,Z1135,Z1135⟩,(R u109 Z1905 109),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5024 u38 38) u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,(R (R Z7196 u16 16) u80 80),Z1330,Z1330⟩,Z2225,Z3454⟩,⟨⟨Z579,Z5510,Z579,Z579⟩,⟨(R u29 Z1468 29),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2517 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4378,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1761,(R Z7689 u40 40),Z1761,Z1761⟩,(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨⟨Z296,Z4832,Z296,Z296⟩,⟨(R Z1173 u24 24),Z6869,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1996,(R u127 Z3255 127)⟩,⟨⟨Z499,Z5237,Z499,Z499⟩,⟨Z1357,(R (R Z7304 u16 16) u80 80),Z1357,Z1357⟩,(R u60 Z2262 60),Z3503⟩,⟨⟨(R Z612 u80 80),(R (R Z5567 u42 42) u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7472 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2552 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4494 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1037 84),(R Z6719 u24 24),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1822,(R Z7745 u40 40),Z1822,Z1822⟩,(R (R Z2971 u42 42) u62 62)⟩,⟨⟨Z321,(R (R Z4871 u38 38) u48 48),Z321,Z321⟩,⟨(R u84 Z1228 84),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u109 Z2122 109),Z3325⟩,⟨⟨Z522,(R (R Z5278 u38 38) u42 42),Z522,Z522⟩,⟨Z1394,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1394,Z1394⟩,(R u109 Z2318 109),Z3574⟩,⟨⟨(R Z771 u80 80),(R (R Z5627 u48 48) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z7577 u24 24) u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4103 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z920 84),(R Z5719 u38 38),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7646 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u84 Z181 84),(R (R Z4604 u38 38) u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,(R Z6820 u24 24),Z1114,Z1114⟩,⟨Z1857,(R Z7809 u40 40),Z1857,Z1857⟩,(R u60 Z3054 60)⟩,⟨⟨Z382,Z4991,Z382,Z382⟩,⟨(R u93 Z1293 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2209,Z3412⟩,⟨⟨Z557,(R Z5459 u48 48),Z557,Z557⟩,⟨(R u60 Z1429 60),(R (R Z7438 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2505 49),Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z967 84),(R (R Z5796 u38 38) u42 42),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,(R (R Z7662 u24 24) u40 40),Z1712,Z1712⟩,(R u126 Z2780 126)⟩,⟨⟨(R u14 Z258 14),(R Z4775 u38 38),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1144,(R Z6848 u40 40),Z1144,Z1144⟩,Z1953,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z447 65),(R Z5036 u42 42),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z7227 u24 24),Z1337,Z1337⟩,Z2232,Z3463⟩,⟨⟨(R Z586 u16 16),(R Z5527 u48 48),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2522,Z3763⟩⟩,⟨⟨⟨Z87,(R Z4404 u48 48),Z87,Z87⟩,⟨(R u84 Z1025 84),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1770,(R Z7707 u40 40),Z1770,Z1770⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z300,(R Z4840 u38 38),Z300,Z300⟩,⟨Z1181,(R (R Z6932 u16 16) u80 80),Z1181,Z1181⟩,(R (R Z2003 u37 37) u47 47),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z506 u78 78),Z5247,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1368,(R Z7345 u40 40),Z1368,Z1368⟩,Z2273,Z3528⟩,⟨⟨(R Z617 u80 80),(R Z5589 u38 38),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2556 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4522 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1041 84),(R (R Z6764 u16 16) u80 80),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1832,(R Z7753 u64 64),Z1832,Z1832⟩,(R u126 Z2990 126)⟩,⟨⟨Z332,(R (R Z4884 u42 42) u48 48),Z332,Z332⟩,⟨Z1235,(R Z7008 u64 64),Z1235,Z1235⟩,Z2170,Z3335⟩,⟨⟨Z532,(R (R Z5287 u48 48) u103 103),Z532,Z532⟩,⟨Z1406,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1406,Z1406⟩,(R u109 Z2326 109),Z3589⟩,⟨⟨Z776,(R Z5655 u103 103),Z776,Z776⟩,⟨(R u29 Z1567 29),(R Z7605 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2613 113),(R Z4013 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4202,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z924 84),(R Z5732 u42 42),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1653 u80 80),(R Z7650 u24 24),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u84 Z187 84),(R Z4651 u42 42),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1119 u24 24),(R Z6824 u24 24),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1861,(R u60 Z3061 60)⟩,⟨⟨Z392,(R Z5003 u38 38),Z392,Z392⟩,⟨Z1310,(R Z7129 u40 40),Z1310,Z1310⟩,(R (R Z2215 u41 41) u47 47),Z3432⟩,⟨⟨Z562,(R (R Z5473 u38 38) u103 103),Z562,Z562⟩,⟨(R u84 Z1444 84),(R (R Z7442 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2509 113),Z3652⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4338 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z972 84),(R (R (R Z5818 u42 42) u48 48) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7667 u24 24),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u56 Z2791 56)⟩,⟨⟨Z277,Z4807,Z277,Z277⟩,⟨Z1148,(R Z6856 u40 40),Z1148,Z1148⟩,Z1962,(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨(R u14 Z465 14),(R Z5213 u38 38),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1347,Z7283,Z1347,Z1347⟩,Z2238,Z3488⟩,⟨⟨Z593,(R Z5537 u48 48),Z593,Z593⟩,⟨(R u93 Z1486 93),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2528 49),Z3809⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4442 u42 42),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1029 84),(R (R Z6338 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1812 u103 103),(R Z7733 u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z308,(R Z4851 u103 103),Z308,Z308⟩,⟨Z1190,(R (R Z6936 u16 16) u80 80),Z1190,Z1190⟩,Z2074,(R u127 Z3300 127)⟩,⟨⟨(R Z510 u78 78),(R Z5259 u38 38),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1378,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1378,Z1378⟩,Z2283,Z3538⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5602,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2576 49),Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4533 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1051 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1839 u40 40),(R Z7770 u40 40),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2999⟩,⟨⟨Z347,Z4956,Z347,Z347⟩,⟨(R u84 Z1244 84),(R Z7060 u40 40),(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2177,Z3351⟩,⟨⟨Z541,(R Z5422 u38 38),Z541,Z541⟩,⟨Z1410,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),Z1410,Z1410⟩,(R u109 Z2412 109),Z3613⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5665 u42 42),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7633 u24 24),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2617 113),(R Z4032 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R (R Z5754 u38 38) u42 42),Z934,Z934⟩,⟨(R Z1657 u80 80),(R Z7654 u24 24),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u56 Z2747 56)⟩,⟨⟨(R u65 Z227 65),(R Z4673 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,(R (R Z6828 u24 24) u64 64),Z1125,Z1125⟩,Z1866,(R u60 Z3068 60)⟩,⟨⟨(R Z401 u80 80),(R Z5016 u48 48),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1322,Z1322⟩,Z2220,Z3437⟩,⟨⟨Z568,(R (R Z5481 u42 42) u103 103),Z568,Z568⟩,⟨Z1451,(R (R Z7446 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2513 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4351 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),(R Z5982 u24 24),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1755,(R (R Z7677 u24 24) u64 64),Z1755,Z1755⟩,(R u127 Z2828 127)⟩,⟨⟨Z289,(R Z4821 u48 48),Z289,Z289⟩,⟨(R Z1169 u24 24),(R Z6861 u40 40),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1972 u110 110),(R u127 Z3244 127)⟩,⟨⟨(R Z483 u42 42),(R Z5228 u42 42),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1353,(R (R Z7298 u16 16) u80 80),Z1353,Z1353⟩,Z2242,Z3495⟩,⟨⟨Z601,(R (R Z5554 u38 38) u48 48),Z601,Z601⟩,⟨(R u93 Z1491 93),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2532 49),Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4452 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1033 84),(R Z6466 u24 24),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1817 u103 103),(R Z7740 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z316,(R Z4861 u42 42),Z316,Z316⟩,⟨Z1197,(R (R Z6940 u16 16) u80 80),Z1197,Z1197⟩,(R u109 Z2110 109),Z3319⟩,⟨⟨Z516,(R Z5263 u48 48),Z516,Z516⟩,⟨Z1383,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1383,Z1383⟩,(R Z2291 u124 124),Z3564⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5612 u48 48),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7503 u24 24),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u49 Z2588 49),Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4557 u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,(R Z7774 u40 40),Z1849,Z1849⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z351 u103 103),(R Z4970 u38 38),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R Z2184 u110 110),Z3359⟩,⟨⟨Z545,(R Z5438 u48 48),Z545,Z545⟩,⟨Z1414,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1414,Z1414⟩,Z2466,Z3617⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5682 u48 48) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),(R Z7637 u24 24),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 (R u56 Z2645 56) 60),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4094 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u20 20),Z5711,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7643 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u84 Z175 84),(R (R Z4593 u38 38) u42 42),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1095,(R Z6810 u40 40),Z1095,Z1095⟩,⟨Z1854,Z7785,Z1854,Z1854⟩,(R u127 Z3043 127)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4982 u38 38),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1286 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2197,Z3395⟩,⟨⟨Z551,Z5454,Z551,Z551⟩,⟨(R u60 Z1423 60),(R (R Z7435 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2484 u80 80) u110 110),Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4236 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),(R Z5774 u48 48),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7659 u24 24) u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u126 Z2777 126)⟩,⟨⟨Z247,Z4745,Z247,Z247⟩,⟨Z1137,Z6842,Z1137,Z1137⟩,(R u109 Z1906 109),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5029 u42 42) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,(R (R Z7200 u16 16) u80 80),Z1333,Z1333⟩,Z2229,Z3455⟩,⟨⟨Z580,(R Z5514 u42 42),Z580,Z580⟩,⟨(R u29 Z1470 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2518 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4401 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),(R (R Z6306 u16 16) u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1762,Z7690,Z1762,Z1762⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨(R Z297 u78 78),(R Z4833 u48 48),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1177,(R Z6873 u64 64),Z1177,Z1177⟩,(R (R (R Z1998 u37 37) u40 40) u47 47),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z500,(R Z5240 u42 42),Z500,Z500⟩,⟨Z1358,(R (R Z7305 u16 16) u80 80),Z1358,Z1358⟩,Z2269,Z3505⟩,⟨⟨(R Z613 u80 80),(R Z5572 u48 48),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,(R (R Z7475 u16 16) u80 80),Z1500,Z1500⟩,(R u113 Z2553 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4495 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1038 84),(R (R Z6733 u16 16) u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1826,(R Z7746 u40 40),Z1826,Z1826⟩,(R u126 Z2978 126)⟩,⟨⟨Z328,(R Z4877 u103 103),Z328,Z328⟩,⟨Z1230,(R Z6972 u24 24),Z1230,Z1230⟩,Z2133,Z3327⟩,⟨⟨Z524,(R Z5279 u38 38),Z524,Z524⟩,⟨Z1395,(R (R Z7416 u16 16) u80 80),Z1395,Z1395⟩,(R u109 Z2319 109),Z3575⟩,⟨⟨(R Z772 u80 80),(R (R Z5633 u42 42) u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),(R Z7580 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2603 113),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z921 84),(R (R Z5720 u38 38) u48 48),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7647 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z184 84),(R (R Z4630 u48 48) u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1116 u24 24),(R (R Z6821 u24 24) u40 40),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,(R Z7813 u40 40),Z1858,Z1858⟩,(R u60 Z3055 60)⟩,⟨⟨Z385,Z4992,Z385,Z385⟩,⟨Z1304,(R Z7108 u24 24),Z1304,Z1304⟩,(R (R Z2210 u41 41) u47 47),Z3417⟩,⟨⟨Z559,(R Z5464 u38 38),Z559,Z559⟩,⟨(R u60 Z1432 60),(R (R Z7439 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2506 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z969 84),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7664 u24 24) u40 40),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u14 Z261 14),Z4778,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1145,Z6849,Z1145,Z1145⟩,Z1954,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z455,(R (R Z5037 u42 42) u48 48),Z455,Z455⟩,⟨Z1341,(R (R Z7237 u24 24) u64 64),Z1341,Z1341⟩,Z2235,Z3464⟩,⟨⟨(R Z588 u16 16),(R Z5533 u38 38),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2524 49),Z3765⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨(R u84 Z1026 84),(R (R Z6322 u16 16) u80 80),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1782,(R Z7708 u40 40),Z1782,Z1782⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,⟨⟨Z302,(R Z4844 u48 48),Z302,Z302⟩,⟨Z1184,(R (R Z6933 u16 16) u80 80),Z1184,Z1184⟩,Z2067,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z507 u78 78),Z5248,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1369,(R Z7354 u40 40),Z1369,Z1369⟩,Z2275,Z3531⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5593 u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z7481 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2557 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4523 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R Z6771 u40 40),Z1042,Z1042⟩,⟨Z1833,Z7754,Z1833,Z1833⟩,(R u126 Z2991 126)⟩,⟨⟨Z334,(R Z4889 u48 48),Z334,Z334⟩,⟨(R u84 Z1238 84),(R Z7021 u64 64),(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2171,Z3337⟩,⟨⟨Z534,(R Z5292 u42 42),Z534,Z534⟩,⟨Z1407,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1407,Z1407⟩,(R (R (R u109 Z2328 109) u110 110) u125 125),Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5658 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z7607 u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2614 113),(R Z4015 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5733 u42 42) u48 48),Z926,Z926⟩,⟨Z1654,(R (R Z7651 u24 24) u64 64),Z1654,Z1654⟩,(R Z2731 u125 125)⟩,⟨⟨Z189,(R (R Z4653 u42 42) u48 48),Z189,Z189⟩,⟨(R Z1121 u24 24),(R Z6825 u24 24),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1862,(R u60 Z3062 60)⟩,⟨⟨Z395,(R Z5004 u103 103),Z395,Z395⟩,⟨Z1315,(R Z7147 u40 40),Z1315,Z1315⟩,Z2217,Z3433⟩,⟨⟨Z563,(R (R Z5474 u38 38) u42 42),Z563,Z563⟩,⟨Z1445,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1445,Z1445⟩,(R u113 Z2510 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4346,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R Z5823 u48 48) u103 103),Z979,Z979⟩,⟨Z1749,(R Z7668 u24 24),Z1749,Z1749⟩,(R u56 Z2793 56)⟩,⟨⟨Z283,(R Z4808 u48 48),Z283,Z283⟩,⟨Z1160,(R Z6858 u40 40),Z1160,Z1160⟩,Z1963,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨(R u14 Z470 14),(R Z5215 u42 42),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1348,(R (R Z7294 u16 16) u80 80),Z1348,Z1348⟩,Z2239,Z3489⟩,⟨⟨Z594,(R Z5542 u38 38),Z594,Z594⟩,⟨(R u93 Z1487 93),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2529 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4449 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1030 84),(R (R Z6342 u16 16) u80 80),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1813 u103 103),Z7734,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z309,(R Z4852 u42 42),Z309,Z309⟩,⟨Z1193,(R (R Z6937 u16 16) u80 80),Z1193,Z1193⟩,(R (R Z2079 u103 103) u120 120),(R u126 Z3306 126)⟩,⟨⟨(R Z511 u78 78),(R Z5260 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1380,(R (R Z7400 u16 16) u80 80),Z1380,Z1380⟩,Z2286,Z3540⟩,⟨⟨Z724,(R Z5603 u48 48),Z724,Z724⟩,⟨(R u93 Z1528 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2578 49),Z3864⟩⟩,⟨⟨⟨Z141,(R Z4534 u48 48),Z141,Z141⟩,⟨(R u29 Z1056 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,(R Z7771 u40 40),Z1845,Z1845⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z348 u103 103),(R Z4957 u38 38),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1251 u120 120),(R (R Z7068 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2178,Z3352⟩,⟨⟨Z542,(R Z5426 u48 48),Z542,Z542⟩,⟨Z1411,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1411,Z1411⟩,(R u127 (R u109 Z2420 109) 127),Z3614⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5667 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z7634 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2628,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4219 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R Z5755 u38 38),Z936,Z936⟩,⟨(R Z1658 u80 80),(R Z7655 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2759 u38 38) u62 62)⟩,⟨⟨(R u65 Z232 65),(R Z4675 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z6831 u40 40),Z1131,Z1131⟩,Z1867,(R u60 Z3072 60)⟩,⟨⟨Z402,(R (R Z5021 u38 38) u103 103),Z402,Z402⟩,⟨Z1327,(R (R Z7191 u16 16) u80 80),Z1327,Z1327⟩,Z2222,Z3439⟩,⟨⟨Z569,(R (R Z5483 u48 48) u103 103),Z569,Z569⟩,⟨(R u84 Z1453 84),(R (R Z7447 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2514 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4352 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R (R Z6042 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1756,(R Z7678 u24 24),Z1756,Z1756⟩,(R u127 Z2831 127)⟩,⟨⟨Z292,Z4827,Z292,Z292⟩,⟨(R Z1170 u24 24),Z6863,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1974 u110 110),(R u127 Z3245 127)⟩,⟨⟨Z488,Z5229,Z488,Z488⟩,⟨Z1354,(R (R (R Z7299 u16 16) u40 40) u80 80),Z1354,Z1354⟩,(R u60 Z2250 60),Z3496⟩,⟨⟨Z606,(R (R Z5559 u42 42) u103 103),Z606,Z606⟩,⟨(R u93 Z1493 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2549 113),Z3828⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4470,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1034 84),(R Z6470 u24 24),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1818,(R Z7741 u40 40),Z1818,Z1818⟩,Z2946⟩,⟨⟨Z318,(R Z4863 u48 48),Z318,Z318⟩,⟨Z1198,(R (R Z6941 u16 16) u80 80),Z1198,Z1198⟩,(R u109 Z2115 109),Z3320⟩,⟨⟨Z518,(R Z5268 u38 38),Z518,Z518⟩,⟨Z1384,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1384,Z1384⟩,(R Z2292 u124 124),Z3566⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5618 u38 38) u42 42),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7568 u24 24),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2589 49),Z3881⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4563 u42 42),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1077 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z7776,Z1850,Z1850⟩,(R Z3025 u63 63)⟩,⟨⟨(R Z352 u103 103),(R Z4971 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1261 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R Z2185 u110 110),Z3385⟩,⟨⟨Z546,Z5443,Z546,Z546⟩,⟨Z1416,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1416,Z1416⟩,Z2467,Z3618⟩,⟨⟨Z883,(R (R Z5688 u42 42) u48 48),Z883,Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7638 u24 24),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u84 Z2664 84),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4095 u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z907 u20 20),(R Z5712 u48 48),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7644 u24 24) u40 40),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R Z2705 u37 37) u61 61)⟩,⟨⟨Z178,(R (R Z4601 u38 38) u48 48),Z178,Z178⟩,⟨Z1101,(R Z6818 u24 24),Z1101,Z1101⟩,⟨Z1855,(R Z7799 u40 40),Z1855,Z1855⟩,(R u127 Z3044 127)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4985,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1287 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2198,Z3397⟩,⟨⟨Z555,(R Z5455 u38 38),Z555,Z555⟩,⟨Z1425,(R (R (R Z7436 u16 16) u40 40) u80 80),Z1425,Z1425⟩,(R (R Z2485 u80 80) u110 110),Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R (R Z5790 u38 38) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7660 u24 24) u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u14 Z249 14),(R Z4746 u48 48),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1142,Z6843,Z1142,Z1142⟩,(R Z1920 u103 103),(R u126 Z3195 126)⟩,⟨⟨(R u65 Z441 65),(R Z5030 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1335,Z1335⟩,Z2230,Z3460⟩,⟨⟨Z581,(R Z5516 u48 48),Z581,Z581⟩,⟨(R u29 Z1473 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2519 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4402 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),(R (R Z6310 u16 16) u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1763,(R Z7697 u40 40),Z1763,Z1763⟩,(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩,⟨⟨(R Z298 u78 78),Z4838,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1178,(R (R Z6902 u16 16) u80 80),Z1178,Z1178⟩,(R (R (R Z1999 u37 37) u40 40) u47 47),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z501,Z5241,Z501,Z501⟩,⟨Z1359,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1359,Z1359⟩,Z2270,Z3506⟩,⟨⟨(R Z614 u80 80),Z5587,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z7476 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2554 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4496 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1039 84),(R Z6736 u24 24),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1827,Z7748,Z1827,Z1827⟩,(R u126 Z2979 126)⟩,⟨⟨Z329,(R (R Z4878 u48 48) u103 103),Z329,Z329⟩,⟨(R u84 Z1232 84),(R Z6973 u24 24),(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2164,Z3328⟩,⟨⟨Z529,(R (R Z5280 u38 38) u48 48),Z529,Z529⟩,⟨Z1396,(R (R Z7417 u16 16) u80 80),Z1396,Z1396⟩,(R u109 Z2322 109),Z3577⟩,⟨⟨(R Z773 u80 80),(R Z5638 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R Z7589 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2604 113),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z922 84),(R Z5726 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1647,(R Z7648 u24 24),Z1647,Z1647⟩,(R u113 Z2719 113)⟩,⟨⟨Z185,(R (R Z4631 u48 48) u103 103),Z185,Z185⟩,⟨(R Z1117 u24 24),(R Z6822 u24 24),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,Z7818,Z1859,Z1859⟩,(R u60 Z3056 60)⟩,⟨⟨Z386,(R Z4997 u48 48),Z386,Z386⟩,⟨Z1307,(R (R Z7117 u24 24) u64 64),Z1307,Z1307⟩,(R (R Z2211 u41 41) u47 47),Z3422⟩,⟨⟨Z560,(R Z5466 u42 42),Z560,Z560⟩,⟨(R u84 Z1441 84),(R (R Z7440 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2507 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4330,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z970 84),(R (R Z5802 u38 38) u48 48),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1735 u38 38),(R (R Z7665 u24 24) u40 40),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2787⟩,⟨⟨(R u14 Z264 14),(R Z4779 u48 48),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1146,Z6850,Z1146,Z1146⟩,Z1956,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z459,(R Z5042 u48 48),Z459,Z459⟩,⟨Z1342,Z7244,Z1342,Z1342⟩,Z2236,Z3465⟩,⟨⟨(R Z590 u16 16),(R Z5534 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2525 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4426,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1027 84),(R (R Z6326 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1789,(R Z7709 u40 40),Z1789,Z1789⟩,(R u49 Z2895 49)⟩,⟨⟨Z304,Z4849,Z304,Z304⟩,⟨Z1186,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1186,Z1186⟩,Z2069,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z508 u78 78),(R Z5251 u42 42),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1375,(R Z7362 u40 40),Z1375,Z1375⟩,Z2279,Z3533⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5598,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2558 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4527 u42 42),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z7758 u64 64),Z1834,Z1834⟩,Z2992⟩,⟨⟨Z340,(R Z4928 u38 38),Z340,Z340⟩,⟨(R u84 Z1239 84),(R (R Z7038 u16 16) u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2172,Z3339⟩,⟨⟨Z536,(R (R Z5293 u42 42) u48 48),Z536,Z536⟩,⟨Z1408,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1408,Z1408⟩,(R u109 Z2409 109),Z3593⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5663 u38 38),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z7609 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2615 113),(R Z4030 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R Z5738 u48 48),Z927,Z927⟩,⟨(R Z1655 u80 80),(R (R Z7652 u24 24) u40 40),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2734⟩,⟨⟨(R u65 Z221 65),(R (R Z4655 u42 42) u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R Z6826 u24 24),Z1122,Z1122⟩,Z1863,(R u60 Z3066 60)⟩,⟨⟨Z398,Z5006,Z398,Z398⟩,⟨Z1316,(R Z7148 u40 40),Z1316,Z1316⟩,Z2218,Z3434⟩,⟨⟨Z565,(R Z5475 u38 38),Z565,Z565⟩,⟨(R u84 Z1447 84),(R (R Z7444 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2511 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4349 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R (R Z5838 u42 42) u48 48),Z980,Z980⟩,⟨Z1751,(R Z7669 u24 24),Z1751,Z1751⟩,(R u56 Z2794 56)⟩,⟨⟨Z285,(R Z4817 u38 38),Z285,Z285⟩,⟨Z1161,(R Z6859 u40 40),Z1161,Z1161⟩,Z1966,(R u127 Z3242 127)⟩,⟨⟨(R u14 Z471 14),(R Z5217 u48 48),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1349,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1349,Z1349⟩,Z2240,Z3491⟩,⟨⟨Z599,(R Z5546 u48 48),Z599,Z599⟩,⟨(R u93 Z1489 93),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2530 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4450 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1031 84),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1814 u103 103),Z7735,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z310,Z4853,Z310,Z310⟩,⟨Z1195,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1195,Z1195⟩,(R (R Z2080 u103 103) u120 120),Z3317⟩,⟨⟨Z512,(R Z5261 u42 42),Z512,Z512⟩,⟨Z1381,(R (R (R Z7403 u16 16) u40 40) u80 80),Z1381,Z1381⟩,(R Z2289 u124 124),Z3542⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5608 u38 38),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u49 Z2579 49),Z3866⟩⟩,⟨⟨⟨Z159,(R Z4535 u48 48),Z159,Z159⟩,⟨(R u29 Z1057 29),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,(R Z7772 u40 40),Z1846,Z1846⟩,(R u60 Z3007 60)⟩,⟨⟨(R Z349 u103 103),(R Z4958 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1254,(R (R Z7069 u16 16) u80 80),Z1254,Z1254⟩,Z2182,Z3355⟩,⟨⟨Z543,Z5432,Z543,Z543⟩,⟨Z1412,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1412,Z1412⟩,(R u109 Z2421 109),Z3615⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5673 u38 38) u42 42),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z7635 u24 24) u40 40),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 (R u56 Z2633 56) 60),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4233 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R Z5756 u38 38) u48 48),Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7656 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z233 65),(R Z4676 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,Z6839,Z1133,Z1133⟩,Z1868,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z405 u80 80),(R (R Z5022 u38 38) u42 42),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1328,(R (R Z7193 u16 16) u80 80),Z1328,Z1328⟩,Z2223,Z3451⟩,⟨⟨Z573,(R (R Z5489 u42 42) u48 48),Z573,Z573⟩,⟨(R u84 Z1456 84),(R (R Z7451 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2515 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4370,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),(R (R Z6110 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1759,(R (R Z7681 u24 24) u64 64),Z1759,Z1759⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z294 u78 78),Z4828,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1171 u24 24),Z6864,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R Z1975 u110 110),(R u127 Z3246 127)⟩,⟨⟨Z489,(R Z5230 u48 48),Z489,Z489⟩,⟨Z1355,(R (R Z7300 u16 16) u80 80),Z1355,Z1355⟩,Z2251,Z3498⟩,⟨⟨Z607,(R Z5560 u103 103),Z607,Z607⟩,⟨(R u93 Z1494 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2550 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4471,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1035 84),Z6578,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1820,(R Z7743 u40 40),Z1820,Z1820⟩,(R u60 Z2950 60)⟩,⟨⟨Z319,(R (R Z4868 u38 38) u103 103),Z319,Z319⟩,⟨Z1199,(R (R Z6943 u16 16) u80 80),Z1199,Z1199⟩,(R u109 Z2116 109),Z3321⟩,⟨⟨Z519,(R Z5270 u42 42),Z519,Z519⟩,⟨Z1385,(R (R Z7412 u16 16) u80 80),Z1385,Z1385⟩,(R Z2293 u124 124),Z3569⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z5619 u38 38),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨Z1553,(R Z7569 u24 24),Z1553,Z1553⟩,(R u49 Z2590 49),Z3982⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4567,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z7777,Z1851,Z1851⟩,(R u127 Z3037 127)⟩,⟨⟨Z353,(R Z4974 u48 48),Z353,Z353⟩,⟨(R u29 Z1266 29),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R Z2187 u110 110),Z3392⟩,⟨⟨Z547,Z5444,Z547,Z547⟩,⟨(R u60 Z1417 60),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2469,Z3619⟩,⟨⟨Z901,(R Z5693 u48 48),Z901,Z901⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7639 u24 24),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u84 Z2670 84),Z4078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24378 ok24378)
