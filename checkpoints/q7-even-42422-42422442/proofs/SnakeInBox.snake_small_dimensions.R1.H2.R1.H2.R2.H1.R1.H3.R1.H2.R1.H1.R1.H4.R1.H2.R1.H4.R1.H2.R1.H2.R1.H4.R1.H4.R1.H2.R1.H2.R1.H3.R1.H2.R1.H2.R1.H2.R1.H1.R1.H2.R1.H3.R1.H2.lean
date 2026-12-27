import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 286736) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 139649252048936) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449698375) (lf 1130511268139532302) (lf 7449698375) (lf 7449698375)) (node (lf 68727329415253) (lf 8560226076996030562318) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9740205152082650513412) (lf 13690830883) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466519) (lf 8265060175009817395246) (lf 1466519) (lf 1466519)) (node (lf 9076798001593970114710) (lf 11812429880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606910172) (lf 1107982275423682582) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3556941843) (lf 900818886352863248) (lf 3556941843) (lf 3556941843)) (node (lf 12953575599) (lf 123158187999296) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 138002668879952) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 107763951239224) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 8264952079822667284510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 9372062999808240975958) (lf 7047028807) (lf 7047028807)) (node (lf 2023655) (lf 1153003977374351372) (lf 2023655) (lf 2023655)) (node (lf 3318163) (lf 1153049061244076102) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873778601320824964) (lf 963857187447791646) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11142328850567594852366) (lf 7896071249239915102252) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 1130511268542185492) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798732086666477846614) (lf 8560027921910960783380) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 13624270987) (lf 1135024762163740739) (lf 13624270987) (lf 13624270987)) (node (lf 499755) (lf 138550143057966) (lf 499755) (lf 499755)) (node (lf 761931) (lf 16845766772) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 8781541974282720559126) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10256777031044682629126) (lf 918844280247222288) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17248559295) (lf 9150539933640156676168) (lf 17248559295) (lf 17248559295)) (node (lf 942181) (lf 1130538762238869612) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 1062963873080770640) (lf 3359023) (lf 3359023))) (node (node (lf 1384583) (lf 7896161313535881281566) (lf 1384583) (lf 1384583)) (node (lf 128107132035271) (lf 1130485978969063432) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 8560226075896518934540) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 918828887084392492) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766697) (lf 9371864818334892130348) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 17114783959) (lf 8560172037099036901396) (lf 17114783959) (lf 17114783959))) (node (node (lf 112161729912964) (lf 900806791724777488) (lf 112161729912964) (lf 112161729912964)) (node (lf 1466523) (lf 116560312827956) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 16845275192) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 96768029556772) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 1144030862041055248) (lf 10134659209) (lf 10134659209)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1153003977105915912) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 140750776483896) (lf 3506497) (lf 3506497))) (node (node (lf 15637815465) (lf 9372062969021915398174) (lf 15637815465) (lf 15637815465)) (node (lf 15772246155) (lf 1130533257969762312) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 8707538820807587446798) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3449251))) (node (node (node (lf 1122439) (lf 918839882200670272) (lf 1122439) (lf 1122439)) (node (lf 31339638579221) (lf 9372080991117006307372) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986667591) (lf 891802896575283236) (lf 7986667591) (lf 7986667591)) (node (lf 16712122600) (lf 792723704437309462) (lf 16712122600) (lf 16712122600))) (node (node (lf 95668115988614) (lf 918828887084204048) (lf 95668115988614) (lf 95668115988614)) (node (lf 1024061) (lf 109964048269376) (lf 1024061) (lf 1024061)) (node (lf 14832804045) (lf 936857584546742342) (lf 14832804045) (lf 14832804045)) (node (lf 3260681) (lf 8560172045895129923620) (lf 3260681) (lf 3260681))) (node (node (lf 1288081174635470862) (lf 9371702681051725103134) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217821732469624815622) (lf 123159530176596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1153029265873731592) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 8560226106682844512324) (lf 3457357) (lf 3457357))) (node (node (lf 1053937981860438154) (lf 7896107275837910876200) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306155323589) (lf 936833944040112140) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 1044931880103510030) (lf 69826438324271) (lf 69826438324271)) (lf 86865915133968)))) (node (node (node (node (lf 548871) (lf 138546787147792) (lf 548871) (lf 548871)) (node (lf 130303739076749) (lf 7084360466799689891884) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879407054918) (lf 1062934733740933134) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 66528305913909) (lf 6051207677487115059220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13490004103) (lf 1135019264605519939) (lf 13490004103) (lf 13490004103)) (node (lf 2023615) (lf 116559910174766) (lf 2023615) (lf 2023615)) (node (lf 6510272585) (lf 138001864065092) (lf 6510272585) (lf 6510272585)) (node (lf 1139548160517701820) (lf 936831191234314262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10182981059645083369476) (lf 12080021520) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564831) (lf 136352327729216) (lf 1564831) (lf 1564831)) (node (lf 17114587295) (lf 1130533264412213352) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 129754184122424) (lf 3490079) (lf 3490079))) (node (node (lf 95119098552453) (lf 7527136360068471586846) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 9298276029010826690656) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004648) (lf 7674584201973245181964) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490145) (lf 1044949470544724048) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 9298023798844391161900) (lf 12819243183) (lf 12819243183)) (node (lf 15034097868) (lf 1062934734143586324) (lf 15034097868) (lf 15034097868)) (node (lf 16712130803) (lf 936845489449074708) (lf 16712130803) (lf 16712130803))) (node (node (lf 3020038157) (lf 15033983072) (lf 3020038157) (lf 3020038157)) (node (lf 417835) (lf 105565196386356) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 17181925552) (lf 1810643) (lf 1810643)) (node (lf 141304358969569) (lf 8781587010278994346006) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10671546503) (lf 1117002666804314128) (lf 10671546503) (lf 10671546503)) (node (lf 1153027620231151792) (lf 9298122893429356281928) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106994141370981130044981282) (lf 140754334629998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 1108015262517346412) (lf 3424565) (lf 3424565))) (node (node (lf 1892527) (lf 8265105202209998159902) (lf 1892527) (lf 1892527)) (node (lf 114912455598217) (lf 138000521560072) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 5534689832924518449166) (lf 1925227) (lf 1925227)) (lf 3342701))) (node (node (node (lf 13221666949) (lf 918829986596020270) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944616) (lf 9298113870836938735660) (lf 105564995944616) (lf 105564995944616)) (node (lf 5704818709) (lf 1062934734277804054) (lf 5704818709) (lf 5704818709)) (node (lf 8121147509) (lf 8560181044298291658772) (lf 8121147509) (lf 8121147509))) (node (node (lf 25840603766799) (lf 1116979577059786768) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056347) (lf 9371909858729212428340) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 1130512371275055172) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 1044931881579905060) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 1117015860944044048) (lf 1302683) (lf 1302683)) (node (lf 125907840344261) (lf 9150593979034708475980) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 96766150508552) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 140751447654456) (lf 3195205) (lf 3195205))) (node (node (lf 128104447385737) (lf 94569274638376) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 137997837041672) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 1153003977508569102) (lf 139104127590605) (lf 139104127590605)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 9297969756748374245422) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1130517866685792292) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 7674584207470803320854) (lf 1040507) (lf 1040507))) (node (node (lf 44531361898505) (lf 1116987273641295888) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058221) (lf 112163071557696) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1062958374113345606) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 8781541981979301953572) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140077751713934) (lf 94568603549726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575462789314) (lf 138552693194836) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 8560226073697495678984) (lf 7047274567) (lf 7047274567)) (node (lf 3457359) (lf 1044942873474957380) (lf 3457359) (lf 3457359))) (node (node (lf 11068316684945203691532) (lf 8265060171711282511912) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121509793800333) (lf 1130533258238197772) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485231) (lf 891790796243009550) (lf 140203773485231) (lf 140203773485231)) (lf 95662008287248)))) (node (node (node (node (lf 1204357) (lf 878294296917508126) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 7896017206044386557996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 140747891392526) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389332) (lf 8559964871516177481748) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 900812293645844612) (lf 1008922877850550356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 66524816023605) (lf 8265105211006091182126) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967253) (lf 138002669371472) (lf 8120967253) (lf 8120967253)) (node (lf 14093884496544365527102) (lf 140747555143702) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14295408773) (lf 900825483422728208) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 9372081002112122585152) (lf 17114325151) (lf 17114325151)) (node (lf 15101321425) (lf 140753058881640) (lf 15101321425) (lf 15101321425)) (node (lf 3260709) (lf 936856486444400708) (lf 3260709) (lf 3260709))) (node (node (lf 125906229502117) (lf 9371810767442782191646) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 139654620758136) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757233557544) (lf 96766419435532) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3195235) (lf 1153051260938453072) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630618117) (lf 1135014319085289502) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 9150485875051465343020) (lf 11745452175) (lf 11745452175)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 136905775440087) (lf 891794094777892884) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 81000834017446539126980612) (lf 16913031292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548459) (lf 7896107282434980642868) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 138001997414456) (lf 1827027) (lf 1827027)) (node (lf 141304224751809) (lf 1044917584707518486) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1761431) (lf 13690830864) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 139651399532616) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 792710509358055432) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 1044942872669356088) (lf 3359035) (lf 3359035))) (node (node (lf 57728185999397) (lf 123155906297886) (lf 57728185999397) (lf 57728185999397)) (node (lf 936859236700815496) (lf 1130511267736879112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 8707529813608332689422) (lf 15906726091) (lf 15906726091)) (lf 3228021))) (node (node (node (lf 1006706695) (lf 11677491246) (lf 1006706695) (lf 1006706695)) (node (lf 1482931) (lf 123156845821996) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 140747891458070) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147449) (lf 8707800032884510294036) (lf 8121147449) (lf 8121147449))) (node (node (lf 25840603750407) (lf 810740295393411088) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362575917) (lf 9371954894725486215220) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1130531062973005892) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 140749300858916) (lf 3350935) (lf 3350935))) (node (node (lf 156136825323532) (lf 16912449552) (lf 156136825323532) (lf 156136825323532)) (node (lf 125908377247941) (lf 138552156323916) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 140749300629512) (lf 7852564549) (lf 7852564549)) (node (lf 3342661) (lf 1108015258624950328) (lf 3342661) (lf 3342661))) (node (node (lf 3154485291) (lf 8264952085320225423400) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 140754333794312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598604) (lf 7305649321597894688782) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506557))) (node (node (node (lf 1122313) (lf 918844288233209928) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 8265006131814288850990) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 1130533259848810532) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 1153011674626949142) (lf 2056427) (lf 2056427))) (node (node (lf 1225023080250851336) (lf 918829986595848208) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1564735) (lf 7896161332227578953792) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1130538759688732742) (lf 6510338079) (lf 6510338079)) (node (lf 3293461) (lf 8707800041680603316260) (lf 3293461) (lf 3293461))) (node (node (lf 15033958558) (lf 7895990176750040891422) (lf 15033958558) (lf 15033958558)) (node (lf 1035945575395639430) (lf 9372081013107238862932) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1153056753664835592) (lf 16040927463) (lf 16040927463)) (node (lf 3277145) (lf 1153056757691367492) (lf 3277145) (lf 3277145))) (node (node (lf 11068532865973856010252) (lf 9298113868637915480104) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707800064226900869260) (lf 140754333827084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 140747018272782) (lf 131407344877742) (lf 131407344877742)) (lf 109955995164688)))) (node (node (node (node (lf 1597575) (lf 918821190502998046) (lf 1597575) (lf 1597575)) (node (lf 61026049810447) (lf 9371756731943835041836) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416017) (lf 96767426330644) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 792723704303091732) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 1008923970718318627) (lf 9597722763) (lf 9597722763)) (node (lf 1405189058262892584) (lf 9150593962542034059310) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1549291054145634376) (lf 138004548419692) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 141304358887615) (lf 882787998121885718) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1237015) (lf 12885426192) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 9150503904843137646664) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821469) (lf 129752774901868) (lf 17248821469) (lf 17248821469)) (node (lf 3326251) (lf 1044943977013116998) (lf 3326251) (lf 3326251))) (node (node (lf 1026919682362613892) (lf 112160789856286) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028745) (lf 1130480481410842632) (lf 7047028745) (lf 7047028745)) (node (lf 128108474212521) (lf 1062926485121597452) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178857) (lf 1153056760107286632) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9463472261) (lf 11274616867) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651726) (lf 8265060173910305767468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 85222217941014) (lf 16309215443) (lf 16309215443)) (node (lf 17114783987) (lf 1071938082557067284) (lf 17114783987) (lf 17114783987))) (node (node (lf 112159649513604) (lf 756691601501437968) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564843) (lf 7822338320538517733428) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 129752774836280) (lf 1728715) (lf 1728715)) (node (lf 1157564759124410560) (lf 1153051257046138902) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 118208171532423) (lf 1008922871206674448) (lf 118208171532423) (lf 118208171532423)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 639585917635510280) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 936857579513495608) (lf 3350935) (lf 3350935))) (node (node (lf 11879653541) (lf 136350046027806) (lf 11879653541) (lf 11879653541)) (node (lf 1044949476249731208) (lf 1130517864806744072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 7231799294908138962958) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 1008913530995081268) (lf 4764852231) (lf 4764852231)) (node (lf 1990835) (lf 136350985551916) (lf 1990835) (lf 1990835)) (node (lf 117112082825364) (lf 90170355810340) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121032761) (lf 1044916485195890708) (lf 8121032761) (lf 8121032761))) (node (node (lf 783713206178758790) (lf 1144006672784883728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499765) (lf 9298276004821570879540) (lf 499765) (lf 499765)) (node (lf 1024093) (lf 138001863573572) (lf 1024093) (lf 1024093)) (node (lf 3547567) (lf 1044925280483213348) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1144052852273938448) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 9372081008709192351820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 140746615619592) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511))) (node (node (lf 15772000427) (lf 8265006128515753967656) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 1130493675819008012) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 96766553161742) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408255))) (node (node (node (lf 40134926016521) (lf 954875276826345507) (lf 40134926016521) (lf 40134926016521)) (node (lf 103366241173652) (lf 7896107279136445759534) (lf 103366241173652) (lf 103366241173652)) (node (lf 999917328870719638) (lf 137999716089892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050138345532) (lf 936845489583292438) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013707411) (lf 1116988373152940048) (lf 12013707411) (lf 12013707411)) (node (lf 4228243487) (lf 9298113881832055013440) (lf 4228243487) (lf 4228243487)) (node (lf 1040479) (lf 1130531063778312272) (lf 1040479) (lf 1040479)) (node (lf 3375389) (lf 1153035864822644772) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 9371729702649489375262) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 9371954913417183887446) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 792714907673067532) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 9076734941847163109446) (lf 3391835) (lf 3391835))) (node (node (lf 130303739125925) (lf 9150593959243499175976) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747531) (lf 96767426281486) (lf 7449747531) (lf 7449747531)) (node (lf 7986913395) (lf 7674737325460087685134) (lf 7986913395) (lf 7986913395)) (lf 116553870237712))))) (node (node (node (node (node (lf 155653) (lf 548880) (lf 155653) (lf 155653)) (node (lf 103915728511117) (lf 7822203208151649861676) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449698319) (lf 891797947900542990) (lf 7449698319) (lf 7449698319)) (node (lf 68727329415221) (lf 1153035863346249742) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9740205152083120300038) (lf 13690830915) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2023603) (lf 112161863598126) (lf 2023603) (lf 2023603)) (node (lf 6510272597) (lf 11812167736) (lf 6510272597) (lf 6510272597)) (node (lf 1153060609606910140) (lf 140749300744214) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5704425491) (lf 918833285130780688) (lf 5704425491) (lf 5704425491)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1130538760359821392) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 108863462883384) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414891845003001860) (lf 98966650126366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528713) (lf 136354475212896) (lf 4899528713) (lf 4899528713)) (node (lf 1892551) (lf 792723703766220812) (lf 1892551) (lf 1892551)) (node (lf 3375457) (lf 9076861042636729712710) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 963877533244899358) (lf 1089541) (lf 1089541)) (node (lf 1360147564766552078) (lf 8265006130714777223212) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 53331750363153) (lf 891797948303196180) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798705064518622167126) (lf 96766955814932) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 7453250302387237781643) (lf 1135024766928781398) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1007677) (lf 139649654702126) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 135251742646390) (lf 1007709) (lf 1007709)) (node (lf 141304359002361) (lf 9076689879462610255894) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10671546515) (lf 954873077803057168) (lf 10671546515) (lf 10671546515)) (node (lf 12953559217) (lf 9371900862525073948744) (lf 12953559217) (lf 12953559217)) (node (lf 876647) (lf 140754334613612) (lf 876647) (lf 876647)) (node (lf 3408175) (lf 1107999869354557520) (lf 3408175) (lf 3408175))) (node (node (lf 1892521) (lf 116558836432926) (lf 1892521) (lf 1892521)) (node (lf 114912455614601) (lf 738675560167014408) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 1153035863212032012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178861))) (node (node (node (lf 11074117765) (lf 918841537910636588) (lf 11074117765) (lf 11074117765)) (node (lf 97318457409704) (lf 8265096202707324796972) (lf 97318457409704) (lf 97318457409704)) (node (lf 5704933397) (lf 1130517865746268182) (lf 5704933397) (lf 5704933397)) (node (lf 16577781975) (lf 8707745989688981749780) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 918821190502694928) (lf 1171471) (lf 1171471)) (node (lf 2056371) (lf 9150539922645040398388) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 138005219033144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 882802294994272292) (lf 3187075) (lf 3187075))) (node (node (lf 1237129) (lf 14362001424) (lf 1237129) (lf 1237129)) (node (lf 97926681115941660810297348) (lf 9150548943038434689100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 792723703497785352) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 1044949469739221048) (lf 3522881) (lf 3522881))) (node (node (lf 15637749897) (lf 9372080983420424912926) (lf 15637749897) (lf 15637749897)) (node (lf 1053954476615417994) (lf 1071941932593037320) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 8781325797102559870990) (lf 139104127639757) (lf 139104127639757)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 954868679756505152) (lf 13355786375) (lf 13355786375)) (node (lf 29140480991253) (lf 7896017207143898185774) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839052823) (lf 1130512369127571492) (lf 5839052823) (lf 5839052823)) (node (lf 140754200477928) (lf 738672806019235862) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 783713206178758790) (lf 954857684640038928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953559221) (lf 9150485886046581620800) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1130517868967493702) (lf 16980353237) (lf 16980353237)) (node (lf 3293449) (lf 1153029267752779812) (lf 3293449) (lf 3293449))) (node (node (lf 10671546511) (lf 6641602572536254922782) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 9150593983432754987092) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7674737322161552801800) (lf 1892455) (lf 1892455)) (node (lf 3539277) (lf 8707800059272789360708) (lf 3539277) (lf 3539277))) (node (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1130517865075179532) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 96766553653262) (lf 8523735143) (lf 8523735143)) (lf 107212987154448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 7379508371979579588652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322848423588385046542) (lf 1071941932995690510) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68727329300565) (lf 792716007721582612) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11342520453) (lf 1135019269370642508) (lf 11342520453) (lf 11342520453)) (node (lf 2023575) (lf 9150539919346505515054) (lf 2023575) (lf 2023575)) (node (lf 8120967255) (lf 108863463579718) (lf 8120967255) (lf 8120967255)) (node (lf 2089087) (lf 1044917583901818902) (lf 2089087) (lf 2089087))) (node (node (lf 12147925139) (lf 1116991671687872528) (lf 12147925139) (lf 12147925139)) (node (lf 2089151) (lf 138551351017536) (lf 2089151) (lf 2089151)) (node (lf 1843297) (lf 1130534363923857512) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 11812110392) (lf 3522847) (lf 3522847))) (node (node (lf 125905692598437) (lf 7822284265248361283614) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 9372063005305799114848) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1153011673955860492) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3514795) (lf 1153049061915164752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 1116979577060089886) (lf 4630585349) (lf 4630585349)) (node (lf 11879702671) (lf 7527172396562072010796) (lf 11879702671) (lf 11879702671)) (node (lf 15034097864) (lf 1130533258775068692) (lf 15034097864) (lf 15034097864)) (node (lf 140204444672231) (lf 1062946279015677972) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5167521805) (lf 1144037463741677664) (lf 5167521805) (lf 5167521805)) (node (lf 11585104751533025017898) (lf 9150449850652492824628) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810635) (lf 107762541953080) (lf 1810635) (lf 1810635)) (node (lf 141304358969537) (lf 9076734915458884042774) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1302679) (lf 1135017065582231568) (lf 1302679) (lf 1302679)) (node (lf 565315) (lf 9371954905720602493000) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 138005219033204) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 140753998577782) (lf 3211577) (lf 3211577))) (node (node (lf 126455515512966) (lf 117658348077086) (lf 126455515512966) (lf 126455515512966)) (node (lf 128106595131529) (lf 85221278416904) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 6051198666989325418510) (lf 7449976939) (lf 7449976939)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 963865983540641827) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9371900847131911159852) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 1130534358420930582) (lf 7852433429) (lf 7852433429)) (node (lf 66528440393785) (lf 891794097865015316) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2080514063) (lf 1134993975837704208) (lf 2080514063) (lf 2080514063)) (node (lf 9224227824150015983770) (lf 123157382692916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 936856485035114564) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 1071953479344177188) (lf 3285391) (lf 3285391))) (node (node (lf 1269907) (lf 1135030259721961488) (lf 1269907) (lf 1269907)) (node (lf 112713432342661) (lf 9298167931624653324364) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 891809492369981448) (lf 7852630117) (lf 7852630117)) (node (lf 3227973) (lf 127551134302264) (lf 3227973) (lf 3227973))) (node (node (lf 128104984289417) (lf 8264925063722461151272) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 1107970729612066824) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 792723703900438542) (lf 139104127590573) (lf 139104127590573)) (lf 3416479))) (node (node (node (lf 1237127) (lf 1135012667535679552) (lf 1237127) (lf 1237127)) (node (lf 64325255864341) (lf 7379562416274619760686) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 1044925283906158628) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072827) (lf 8560027923010472411158) (lf 2072827) (lf 2072827))) (node (node (lf 44531361882121) (lf 1135001672419213328) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091061) (lf 9150503900445091135552) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1130533262130511942) (lf 6510338135) (lf 6510338135)) (node (lf 3457297) (lf 891802893958037540) (lf 3457297) (lf 3457297))) (node (node (lf 1581215) (lf 9150359766565317345310) (lf 1581215) (lf 1581215)) (node (lf 963880284776317062) (lf 139652204838996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 1153035862943596552) (lf 7986864231) (lf 7986864231)) (node (lf 3539279) (lf 1153049061109858372) (lf 3539279) (lf 3539279))) (node (node (lf 11068532865973856059428) (lf 112161460944936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886822541) (lf 137998105477132) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 936826793187803150) (lf 140203773452463) (lf 140203773452463)) (lf 107214061027344)))) (node (node (node (node (lf 1597573) (lf 878297595452440606) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 8264952087519248678956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 698140415546802196) (lf 6510223437) (lf 6510223437)) (node (lf 112434676557187077582258228) (lf 8707538824106122330132) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1138699) (lf 14227767363) (lf 1138699) (lf 1138699)) (node (lf 66524279119913) (lf 117659421818926) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120868937) (lf 127555161251944) (lf 8120868937) (lf 8120868937)) (node (lf 115457101795695841518534718) (lf 8560172038198548529174) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14295670933) (lf 918839882200645648) (lf 14295670933) (lf 14295670933)) (node (lf 1581121) (lf 7822338331533634011208) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 140754334580840) (lf 17248821471) (lf 17248821471)) (node (lf 3309861) (lf 1044942877501489220) (lf 3309861) (lf 3309861))) (node (node (lf 810742502202318980) (lf 109961766567966) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047094345) (lf 139654889193596) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 140749300662284) (lf 136904835915977) (lf 136904835915977)) (node (lf 3228003) (lf 9076861061328427384936) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2483200005) (lf 1144021518340046878) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 9298059827641410191404) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 1130493676490096662) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 936830091722686484) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552835723) (lf 17046683715) (lf 112711552835723) (lf 112711552835723)) (node (lf 1548443) (lf 109963242962996) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 138002668585016) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 9076843001849941131286) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10671546515) (lf 1117004865827602448) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 9298276015816687157320) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 630578718380752904) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 1062957271447273528) (lf 3391803) (lf 3391803))) (node (node (lf 57727112224777) (lf 9150593953745941037086) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 891797947497889800) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 6051207674188580175886) (lf 15906726059) (lf 15906726059)) (lf 3309941))) (node (node (node (lf 1543577607) (lf 1116988373152940067) (lf 1543577607) (lf 1543577607)) (node (lf 12148170899) (lf 9150593961442522431532) (lf 12148170899) (lf 12148170899)) (node (lf 120960574963908) (lf 140754333909014) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121131113) (lf 936830094138802196) (lf 8121131113) (lf 8121131113))) (node (node (lf 3154370575) (lf 900812289282998288) (lf 3154370575) (lf 3154370575)) (node (lf 532541) (lf 136351522422836) (lf 532541) (lf 532541)) (node (lf 761941) (lf 1062957274601717828) (lf 761941) (lf 761941)) (node (lf 3416479) (lf 882795691481956388) (lf 3416479) (lf 3416479))) (node (node (lf 156136825651220) (lf 17046683664) (lf 156136825651220) (lf 156136825651220)) (node (lf 117111747289221) (lf 139651667968076) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 882780298319167496) (lf 7852564517) (lf 7852564517)) (node (lf 3162439) (lf 140753326932024) (lf 3162439) (lf 3162439))) (node (node (lf 90068884478223274941366282) (lf 98967321215016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 698136016963354636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 7674584203072756809742) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539325))) (node (node (node (lf 22541129293831) (lf 954873077803057187) (lf 22541129293831) (lf 22541129293831)) (node (lf 103915996881045) (lf 105564793733166) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 1071946881670430756) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 96767090032662) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 954858784151683088) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 8265096213702441074752) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 140750777180230) (lf 778327) (lf 778327)) (node (lf 3162391) (lf 8781587017975575740452) (lf 3162391) (lf 3162391))) (node (node (lf 303139) (lf 8264925058224903012382) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 6051171644292049518604) (lf 16577798375) (lf 16577798375)) (node (lf 3293529) (lf 8560226107782356140102) (lf 3293529) (lf 3293529))) (node (node (lf 97318390292645) (lf 8265105207707556298792) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1130485979371716622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663150) (lf 7305793436785970806798) (lf 139654017663150) (lf 139654017663150)) (lf 109964249595920)))) (node (node (node (node (lf 1204363) (lf 918841536971112478) (lf 1204363) (lf 1204363)) (node (lf 1360121175480811534) (lf 7379562415175108132908) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 6510223377) (lf 96766956363796) (lf 6510223377) (lf 6510223377)) (node (lf 69827109511255) (lf 738671706507608084) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (node (lf 1405189058732695592) (lf 9298167915131978907694) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1549304248285167688) (lf 130853696135278) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 9445881521099734106302) (lf 1153029266813255702) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777031044682629126) (lf 1116998268757737488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028284) (lf 9371864833728054919240) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821457) (lf 138004547928172) (lf 17248821457) (lf 17248821457)) (node (lf 3375405) (lf 1107994371796418630) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682631049348) (lf 9150503881753393463326) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 698136016694919176) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 140746884055052) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211625) (lf 9076870070726705397868) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (node (lf 97318524526761) (lf 112161729380396) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 137998776074262) (lf 14430134419) (lf 14430134419)) (node (lf 16577880279) (lf 81371645542420) (lf 16577880279) (lf 16577880279))) (node (node (lf 918828891447050372) (lf 774706000279355408) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564827) (lf 8265060178308352278580) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 138004547862584) (lf 2056403) (lf 2056403)) (node (lf 1157564759124213952) (lf 1153052356557783062) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 14429708439) (lf 14227767312) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8559928836122088685576) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 1044943972181000248) (lf 3375425) (lf 3375425))) (node (node (lf 11342749833) (lf 138549069316126) (lf 11342749833) (lf 11342749833)) (node (lf 630859) (lf 1044920334828765192) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 7305586271203111387150) (lf 1941613) (lf 1941613)) (lf 3277175))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (node (lf 16308920467) (lf 138550008840236) (lf 16308920467) (lf 16308920467)) (node (lf 990909030104334484) (lf 137999715598372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956300009) (lf 1153049057888632852) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 86871016292486) (lf 810742494416699408) (lf 86871016292486) (lf 86871016292486)) (node (lf 8389107765) (lf 9372080995515052818484) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 1130538759554515012) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 140748494667812) (lf 3383707) (lf 3383707))) (node (node (lf 1288063580368977934) (lf 6420223629252828135454) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412670170696942895236) (lf 117661971955796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 7305793433487435923464) (lf 15638241445) (lf 15638241445)) (node (lf 3342663) (lf 8560181070686570725444) (lf 3342663) (lf 3342663))) (node (node (lf 11745452171) (lf 105564391079976) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 96767426265100) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 882802293517877262) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3473791))) (node (node (node (lf 9740061023700435124228) (lf 954875284275494988) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 99517749035156) (lf 109962840309806) (lf 99517749035156) (lf 99517749035156)) (node (lf 1108007568553951382) (lf 1107975678689460260) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852565098911132447113276) (lf 1044931880640380950) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161191059) (lf 1135002771930857488) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 9371900858127027437632) (lf 8523341871) (lf 8523341871)) (node (lf 778271) (lf 1062963871671484496) (lf 778271) (lf 778271)) (node (lf 3391773) (lf 8707908128071660404772) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 7084360459103108497438) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416071) (lf 136353804124246) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 666609714423037964) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 1153035867104346182) (lf 3473755) (lf 3473755))) (node (node (lf 130303739125901) (lf 9371954888128416448552) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747527) (lf 138000521609230) (lf 7449747527) (lf 7449747527)) (node (lf 16577880275) (lf 8560181040999756775438) (lf 16577880275) (lf 16577880275)) (lf 117653516083216))))) (node (node (node (node (node (lf 155655) (lf 1597456) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862215) (lf 1130512367651176462) (lf 7449862215) (lf 7449862215)) (node (lf 68727597867093) (lf 1153049057485979662) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9740205152083120300036) (lf 13691805772) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16577355927) (lf 9150503890549486485550) (lf 16577355927) (lf 16577355927)) (node (lf 5839167561) (lf 16845766712) (lf 5839167561) (lf 5839167561)) (node (lf 1153060609606779068) (lf 882787994900561942) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3556941829) (lf 954862082686615568) (lf 3556941829) (lf 3556941829)) (node (lf 17114341567) (lf 9298167925027583557696) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 140754334384208) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 114361021104184) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044026257412) (lf 9371756724247253647390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 138553498501216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 738667308461096972) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 140750776860742) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 1008913529518686238) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 105564659515436) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556937) (lf 1044920335634071572) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204444672243) (lf 882802293920530452) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (node (lf 516139) (lf 9372080992216517935150) (lf 516139) (lf 516139)) (node (lf 12765696389844770111562) (lf 138005219508342) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304359002337) (lf 1153030366324899862) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1237139) (lf 963880277192015888) (lf 1237139) (lf 1237139)) (node (lf 17248559293) (lf 117661166649416) (lf 17248559293) (lf 17248559293)) (node (lf 942183) (lf 138004682145902) (lf 942183) (lf 942183)) (node (lf 3457327) (lf 140751448440912) (lf 3457327) (lf 3457327))) (node (node (lf 15503532167) (lf 9150539910550412492830) (lf 15503532167) (lf 15503532167)) (node (lf 128106595147913) (lf 1130493675550572552) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129196200) (lf 1044912087149379596) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3195245))) (node (node (node (lf 13221601413) (lf 954857684640227372) (lf 13221601413) (lf 13221601413)) (node (lf 105564995961004) (lf 116559775957036) (lf 105564995961004) (lf 105564995961004)) (node (lf 46734814781461) (lf 1044920335768289302) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372063017957968363734) (lf 8781532965983954173972) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17043571204107) (lf 954849988058529808) (lf 17043571204107) (lf 17043571204107)) (node (lf 1400987) (lf 8265105214304626065460) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 17181925432) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 891809494249029668) (lf 3195139) (lf 3195139))) (node (node (lf 1220745) (lf 1117010363385823248) (lf 1220745) (lf 1220745)) (node (lf 97926681115943859833552900) (lf 9371909871923351961676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 7674584199774221926408) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 1062963868517138488) (lf 3547567) (lf 3547567))) (node (node (lf 97318121808009) (lf 7527046293573482151976) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 675618017215954958) (lf 139104127639725) (lf 139104127639725)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 12885426211) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 8264952088618760306734) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667543) (lf 936838892849070116) (lf 7986667543) (lf 7986667543)) (node (lf 17181909224) (lf 7231862349700968775702) (lf 17181909224) (lf 17181909224))) (node (node (lf 9346855575561) (lf 1008900880973791248) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953559213) (lf 9371846814931498893376) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 1044943975603830854) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 7674737337554715590692) (lf 3326217) (lf 3326217))) (node (node (lf 12819095695) (lf 7527046288075924013086) (lf 12819095695) (lf 12819095695)) (node (lf 118210990497927) (lf 9371954912317672259668) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 8560181037701221892104) (lf 7449944167) (lf 7449944167)) (node (lf 3359055) (lf 936856482417868868) (lf 3359055) (lf 3359055))) (node (node (lf 59926403964941) (lf 9298059825442386935848) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 1044920335097200652) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291503) (lf 140749300678670) (lf 69826438291503) (lf 69826438291503)) (lf 107213658325008)))) (node (node (node (node (lf 1106053) (lf 139646432993296) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 7527082324569524437036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920488879407054862) (lf 1130534357884059662) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329300533) (lf 675621311724306452) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13490004101) (lf 1144026468625399884) (lf 13490004101) (lf 13490004101)) (node (lf 135252682358934) (lf 9298113871936450363438) (lf 135252682358934) (lf 135252682358934)) (node (lf 8120885321) (lf 138001998282822) (lf 8120885321) (lf 8120885321)) (node (lf 14093884496544902529086) (lf 82471157170198) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14295408787) (lf 1135006070465789968) (lf 14295408787) (lf 14295408787)) (node (lf 12819226783) (lf 139650862661696) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 138004279492712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178789) (lf 17181311032) (lf 3178789) (lf 3178789))) (node (node (lf 99517145063557) (lf 105563719991326) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047028805) (lf 9372081019704308629600) (lf 7047028805) (lf 7047028805)) (node (lf 108807751456828358694338600) (lf 96766418944012) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539297) (lf 1062963869054238800) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 1116999920575774750) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 7822320301741961707564) (lf 16040468655) (lf 16040468655)) (node (lf 123159329734856) (lf 137998642348052) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204444672215) (lf 96766956306452) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 42334217707533) (lf 16643981379) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564861) (lf 9298023803242437673012) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 138001863180344) (lf 2056413) (lf 2056413)) (node (lf 141304358772929) (lf 1153035863883120662) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14429708439) (lf 1144024264971190288) (lf 14429708439) (lf 14429708439)) (node (lf 581699) (lf 136352864600136) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 17181925492) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 891820483057057848) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 9150548917749667250206) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 137997836550152) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 666610813934665742) (lf 7315742763) (lf 7315742763)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1008913530592428078) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3557187603) (lf 117659287601196) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 137998776565782) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147497) (lf 1153030366190682132) (lf 8121147497) (lf 8121147497))) (node (node (lf 3154255887) (lf 1144001175226662928) (lf 3154255887) (lf 3154255887)) (node (lf 1548349) (lf 9150593965840568942644) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 1130517868833275972) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 96768030048292) (lf 3293443) (lf 3293443))) (node (node (lf 1269899) (lf 1144037459110920208) (lf 1269899) (lf 1269899)) (node (lf 125908377215173) (lf 9371954907919625748556) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 936845488643768328) (lf 7315693637) (lf 7315693637)) (node (lf 3260741) (lf 1108013059601662008) (lf 3260741) (lf 3260741))) (node (node (lf 1044931881915941000) (lf 7379508369780556333096) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928820162573) (lf 1130538755527983112) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 738668407972724750) (lf 130307497500845) (lf 130307497500845)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 1144019866924638272) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 7527136368864564609070) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1130531060825522212) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 8781388851895389683734) (lf 2089211) (lf 2089211))) (node (node (lf 1224988445433233416) (lf 1144008871808172048) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16980091053) (lf 9298077853035035983936) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 1130534361642156102) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 1153030367264423972) (lf 3195157) (lf 3195157))) (node (node (lf 1843359) (lf 9297933719155262193694) (lf 1843359) (lf 1843359)) (node (lf 1035937878814244998) (lf 9298276022413756923988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 1153049057083326472) (lf 7449927751) (lf 7449927751)) (node (lf 3178841) (lf 1062957271984472132) (lf 3178841) (lf 3178841))) (node (node (lf 11068532857727317475340) (lf 7896161319033439420456) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 1130538755796418572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663206) (lf 1044913185855307790) (lf 139654017663206) (lf 139654017663206)) (lf 105557613084688)))) (node (node (node (node (lf 1138823) (lf 810734798842003486) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448785) (lf 738675560972320788) (lf 5436448785) (lf 5436448785)) (node (lf 112434528969722038816768052) (lf 675621315750838292) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1006739467) (lf 14228676692) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023593) (lf 9371909855430677545006) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967241) (lf 138004279984232) (lf 8120967241) (lf 8120967241)) (node (lf 141304358953199) (lf 8707745990788493377558) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 117110136283269) (lf 954868679756480528) (lf 117110136283269) (lf 117110136283269)) (node (lf 1441187619047702584) (lf 7896125307828606435400) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 1071986464089030764) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 1071964475265761348) (lf 3326245) (lf 3326245))) (node (node (lf 1026919682631073957) (lf 7896125284738862252062) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5436416009) (lf 11812429947) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 882782497342423052) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309923) (lf 1108013059601760360) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630683653) (lf 963862685005709347) (lf 4630683653) (lf 4630683653)) (node (lf 12819226767) (lf 9371846803936382615596) (lf 12819226767) (lf 12819226767)) (node (lf 16309199059) (lf 96767426347030) (lf 16309199059) (lf 16309199059)) (node (lf 16712130775) (lf 1044916484390191124) (lf 16712130775) (lf 16712130775))) (node (node (lf 112711552835717) (lf 17047249022) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056381) (lf 9150485879449511854132) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 127553751547960) (lf 2056415) (lf 2056415)) (node (lf 141303956119745) (lf 1153049058022850582) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 118208171532435) (lf 1135019264605519888) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630403) (lf 9372081006510169096264) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 6051171642093026263048) (lf 1990887) (lf 1990887)) (node (lf 3473723) (lf 107759924707384) (lf 3473723) (lf 3473723))) (node (node (lf 57728185999369) (lf 9298167906335885885470) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044945627757707400) (lf 1130512367248523272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 792716007318929422) (lf 16040943819) (lf 16040943819)) (lf 3162487))) (node (node (node (lf 4764803079) (lf 1144021519413788718) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 9298167914032467279916) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 96768030367780) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 1153035863748902932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 96217938911371) (lf 1008898681950502928) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389140541) (lf 138550545711156) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 1130533261996294212) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 891802890870915108) (lf 3482023) (lf 3482023))) (node (node (lf 156136825651212) (lf 1135043453861691408) (lf 156136825651212) (lf 156136825651212)) (node (lf 8412670172896167502018) (lf 9298276018015710412876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 891787497708126216) (lf 6778560549) (lf 6778560549)) (node (lf 3211591) (lf 135247850012728) (lf 3211591) (lf 3211591))) (node (node (lf 11745468587) (lf 9150395800859894513704) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 1130481581190922252) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 8560027918612425900046) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3359103))) (node (node (node (lf 40133315338247) (lf 13423370312) (lf 40133315338247) (lf 40133315338247)) (node (lf 846776247694688404) (lf 9150449847353957941294) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 1130534359360454692) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 882802294054748182) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1543675923) (lf 1008901980485435408) (lf 1543675923) (lf 1543675923)) (node (lf 4362592287) (lf 116561118134336) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 140754334302278) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 936838890231824420) (lf 3277079) (lf 3277079))) (node (node (lf 352291) (lf 95668115193886) (lf 352291) (lf 352291)) (node (lf 4899528773) (lf 9150593984532266614870) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 792711609138135052) (lf 15638257863) (lf 15638257863)) (node (lf 3342681) (lf 8707800060372300988486) (lf 3342681) (lf 3342681))) (node (node (lf 97318390292621) (lf 117659019165736) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 738675560569667598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630382) (lf 8560172033800502018062) (lf 139654017630382) (lf 139654017630382)) (lf 112155286855696)))) (node (node (node (node (lf 1597579) (lf 954849988058832926) (lf 1597579) (lf 1597579)) (node (lf 1360147564766552106) (lf 7527136367765052981292) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 53331750395977) (lf 85222083723284) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975260759) (lf 7305649324896429572116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13624254603) (lf 14362894422) (lf 13624254603) (lf 13624254603)) (node (lf 11511308769138242388008) (lf 9371954891426951331886) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1549304248956272712) (lf 138004682637422) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9445881521099733975230) (lf 7674737329858134196246) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1252047976952643590) (lf 1135012667535654928) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 175926223028280) (lf 7896161336625625464904) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942032) (lf 1108015261108060268) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 140750777352262) (lf 3391789) (lf 3391789))) (node (node (lf 1433769) (lf 9298077834343338311710) (lf 1433769) (lf 1433769)) (node (lf 128106595147973) (lf 1130481580922486792) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 7674737324360576057356) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260777) (lf 1108015258625015916) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783085) (lf 9150503889449974857772) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 882790749182656534) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 140747420925972) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 112161729912970) (lf 783713199668314128) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056383) (lf 112162266251316) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 130852286480440) (lf 1728667) (lf 1728667)) (node (lf 1157564758855778496) (lf 140747555635222) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14429642887) (lf 1117009263874179088) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115943860034904130) (lf 9371900864724097204300) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 1152999579059339272) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 108859436351544) (lf 3408193) (lf 3408193))) (node (node (lf 15637749925) (lf 139648580960286) (lf 15637749925) (lf 15637749925)) (node (lf 15772262603) (lf 1130531058946473992) (lf 15772262603) (lf 15772262603)) (node (lf 59930162339885) (lf 7674521152677973508110) (lf 59930162339885) (lf 59930162339885)) (lf 3309943))) (node (node (node (lf 9597689991) (lf 1116991671687995444) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 120960574849172) (lf 882795697320525860) (lf 120960574849172) (lf 120960574849172)) (node (lf 140754200477928) (lf 1062930883705405460) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 95667109314694) (lf 864785690750451728) (lf 95667109314694) (lf 95667109314694)) (node (lf 499757) (lf 7822320312737077985344) (lf 499757) (lf 499757)) (node (lf 15101305037) (lf 140750642962500) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761))) (node (node (lf 1288081172555022350) (lf 8264898036627138740254) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412670172895966150788) (lf 9150548947436481200212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 891820486144081988) (lf 3375437) (lf 3375437))) (node (node (lf 15772016811) (lf 7527172394363048755240) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 138000521592844) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 891809492772634638) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 9740205138888510980100) (lf 963882483530252364) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846776247694688404) (lf 9150485876150976970798) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108003719927611542) (lf 1130538757407031332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224653501) (lf 1071953478404653078) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7748434236364146507923) (lf 1144009971319816208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341855) (lf 117660629778496) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1130533262801600592) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 1044925281288912932) (lf 3473693) (lf 3473693))) (node (node (lf 29139809902597) (lf 7527082316872943042590) (lf 29139809902597) (lf 29139809902597)) (node (lf 57729796874311) (lf 138552827412566) (lf 57729796874311) (lf 57729796874311)) (node (lf 1958119) (lf 8707529812508821061644) (lf 1958119) (lf 1958119)) (node (lf 3490139) (lf 1044943972986585158) (lf 3490139) (lf 3490139))) (node (node (lf 103915728511141) (lf 136350717116456) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436399631) (lf 85221681070094) (lf 5436399631) (lf 5436399631)) (node (lf 16309182643) (lf 8781541969884674048014) (lf 16309182643) (lf 16309182643)) (lf 117660831105040))))) (node (node (node (node (node (lf 286727) (lf 136347495456784) (lf 286727) (lf 286727)) (node (lf 130304812884133) (lf 9150368781461153497132) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449665551) (lf 936833944174329870) (lf 7449665551) (lf 7449665551)) (node (lf 68727597867061) (lf 9076861011850404134926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11342520455) (lf 1117004870861127756) (lf 11342520455) (lf 11342520455)) (node (lf 1564823) (lf 8265096203806836424750) (lf 1564823) (lf 1564823)) (node (lf 8120885333) (lf 107763951951940) (lf 8120885333) (lf 8120885333)) (node (lf 9445872513899808129212) (lf 891795194289520662) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5704687637) (lf 1008905279020367888) (lf 5704687637) (lf 5704687637)) (node (lf 1564847) (lf 9371954901322555981888) (lf 1564847) (lf 1564847)) (node (lf 14967038111) (lf 1062977065811017832) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 127555160834104) (lf 3473695) (lf 3473695))) (node (node (lf 99517413531813) (lf 7379562407478526738462) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 139653010145376) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757368004680) (lf 7305649320498383061004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473761) (lf 1153056757825585222) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 10603749406) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221931) (lf 9150449846254446313516) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027423944) (lf 1130531059751780372) (lf 14027423944) (lf 14027423944)) (node (lf 136905775538391) (lf 891809493175287828) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1140957195) (lf 15033172035) (lf 1140957195) (lf 1140957195)) (node (lf 1007679) (lf 7822284277342989189172) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 17181311131) (lf 1827037) (lf 1827037)) (node (lf 141304359002305) (lf 8560226081394077073430) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14429642899) (lf 13422362640) (lf 14429642899) (lf 14429642899)) (node (lf 17248559281) (lf 9150548940839411433544) (lf 17248559281) (lf 17248559281)) (node (lf 843811) (lf 1130538762373087342) (lf 843811) (lf 843811)) (node (lf 3506479) (lf 129754184188012) (lf 3506479) (lf 3506479))) (node (node (lf 1433735) (lf 9371900839435329765406) (lf 1433735) (lf 1433735)) (node (lf 128107132035269) (lf 96767426232328) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020815994978472) (lf 9076861010750892507148) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3244397))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961000) (lf 9150539918246993887276) (lf 105564995961000) (lf 105564995961000)) (node (lf 7852433477) (lf 1130531059885998102) (lf 7852433477) (lf 7852433477)) (node (lf 2039929) (lf 7674737328758622568468) (lf 2039929) (lf 2039929))) (node (node (lf 17043571204103) (lf 10603446288) (lf 17043571204103) (lf 17043571204103)) (node (lf 2056363) (lf 117659824472116) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 891820488761327684) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 936845490522816548) (lf 3219847) (lf 3219847))) (node (node (lf 10067542152) (lf 15033171984) (lf 10067542152) (lf 10067542152)) (node (lf 117111747322053) (lf 123158993305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1153011673687425032) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 114356994572344) (lf 3178821) (lf 3178821))) (node (node (lf 128104984289445) (lf 7822194198753371848744) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710733) (lf 85221278908424) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 9076473702282449567758) (lf 130307900154029) (lf 130307900154029)) (lf 3375485))) (node (node (node (lf 1171591) (lf 12885450816) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 936838890701586468) (lf 65426781003799) (lf 65426781003799)) (node (lf 1024123) (lf 7305649325995941199894) (lf 1024123) (lf 1024123))) (node (node (lf 44531361898509) (lf 11543085072) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980123837) (lf 7822338327135587500096) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232471756) (lf 1130531063107223622) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3244301) (lf 8560181053094384680996) (lf 3244301) (lf 3244301))) (node (node (lf 14966579343) (lf 8264916051025648255006) (lf 14966579343) (lf 14966579343)) (node (lf 127008023044231) (lf 136353669906516) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1153030365385375752) (lf 7986815079) (lf 7986815079)) (node (lf 3408207) (lf 1153035866970128452) (lf 3408207) (lf 3408207))) (node (node (lf 59926403915789) (lf 7822338313941447966760) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 1062934733606715404) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735087) (lf 882783596854050830) (lf 8523735087) (lf 8523735087)) (lf 94562496643088)))) (node (node (node (node (lf 1138821) (lf 139651063988240) (lf 1138821) (lf 1138821)) (node (lf 8707655931444491223180) (lf 7822230229749414133804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879407022094) (lf 137998239694862) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68727329169461) (lf 7674521155976508391444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490266249) (lf 963886881576763476) (lf 13490266249) (lf 13490266249)) (node (lf 35737953542185) (lf 9371900848231422787630) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510256201) (lf 114361021718608) (lf 6510256201) (lf 6510256201)) (node (lf 14093884496544902398014) (lf 1107967979624529942) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12147925125) (lf 1144013269854748688) (lf 12147925125) (lf 12147925125)) (node (lf 17114325167) (lf 9298276011418640646208) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 1130538761970434152) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 891820490170613828) (lf 3195173) (lf 3195173))) (node (node (lf 99517413499013) (lf 9298023791147809767454) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899512329) (lf 138555109113976) (lf 4899512329) (lf 4899512329)) (node (lf 13282196222757367775272) (lf 936845488912203788) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3162467) (lf 9076861048134287851600) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483134469) (lf 1134993975838007326) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 109962706092076) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 140754333892628) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 882786895388934164) (lf 17114800375) (lf 17114800375))) (node (node (lf 5167751181) (lf 16912449603) (lf 5167751181) (lf 5167751181)) (node (lf 1548467) (lf 7822320306140008218676) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 108862053597240) (lf 1810587) (lf 1810587)) (node (lf 141304224751841) (lf 8707908120375079010326) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14429642887) (lf 954875276826345488) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 138551887888456) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 140754334695542) (lf 1990885) (lf 1990885)) (node (lf 3309881) (lf 936856480001851448) (lf 3309881) (lf 3309881))) (node (node (lf 31338833158153) (lf 9371909846634584522782) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044949476249747652) (lf 882790748243132424) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 7305577264003856629774) (lf 16040960235) (lf 16040960235)) (lf 3195253))) (node (node (node (lf 1105927) (lf 11677319203) (lf 1105927) (lf 1105927)) (node (lf 7717953587) (lf 9371909854331165917228) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 1130538756467507222) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440295481) (lf 8560226080294565445652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 25840603750411) (lf 783718697226534928) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362575925) (lf 9298167918430513791028) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1044942876092203076) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 1107982276363206692) (lf 3318163) (lf 3318163))) (node (node (lf 156134677839884) (lf 16643981328) (lf 156134677839884) (lf 156134677839884)) (node (lf 117111478853765) (lf 136353133035596) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 1044931879700856840) (lf 7315693605) (lf 7315693605)) (node (lf 3293509) (lf 140753058463800) (lf 3293509) (lf 3293509))) (node (node (lf 1400875) (lf 7822230227550390878248) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 140747891343368) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 7231862345302922264590) (lf 139104127393965) (lf 139104127393965)) (lf 3473789))) (node (node (node (lf 1630343) (lf 918844280247222307) (lf 1630343) (lf 1630343)) (node (lf 93091568025198314593337380) (lf 7822284274044454305838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164759) (lf 1062939682415673380) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 738672810045767702) (lf 2056435) (lf 2056435))) (node (node (lf 1225023080250851340) (lf 864786790262095888) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1135012671898681516) (lf 9371864829330008408128) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523620447) (lf 138001997791302) (lf 8523620447) (lf 8523620447)) (node (lf 3277077) (lf 8560226089090658467876) (lf 3277077) (lf 3277077))) (node (node (lf 1843393) (lf 9371720695450234617886) (lf 1843393) (lf 1843393)) (node (lf 8486466154191170060422) (lf 9372062998708729348180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 9076861008551869251592) (lf 7986798663) (lf 7986798663)) (node (lf 3211609) (lf 9076861041537218084932) (lf 3211609) (lf 3211609))) (node (node (lf 11068532865973856059404) (lf 116559507521576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117504253868195217548) (lf 140747891376140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 1071934784022183950) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 109955994902544)))) (node (node (node (node (lf 1204359) (lf 900806791725080606) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 9297969755648862617644) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 1130493676355878932) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187076642734132) (lf 1153003977911222292) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2885787659) (lf 1117009268907638868) (lf 2885787659) (lf 2885787659)) (node (lf 1405189058732695604) (lf 123156980039726) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12691900407449786155080) (lf 129754184507500) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 141304358887647) (lf 8781532967083465801750) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 954862087049461892) (lf 1008911876090232848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047702584) (lf 112163608428616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1130534364192292972) (lf 15101305041) (lf 15101305041)) (node (lf 3375401) (lf 936857585956028486) (lf 3375401) (lf 3375401))) (node (node (lf 1026915284316102788) (lf 8265060166213724373022) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729796874249) (lf 698134917183275016) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 936825693676175372) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342691) (lf 140753058562152) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630814725) (lf 1008913530189774888) (lf 4630814725) (lf 4630814725)) (node (lf 16040452239) (lf 7822338316140471222316) (lf 16040452239) (lf 16040452239)) (node (lf 14295916691) (lf 138000521674774) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 1062930883168108564) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 94567463469188) (lf 1144052856904466556) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 138004279394360) (lf 1826971) (lf 1826971)) (node (lf 1157564759124410592) (lf 9076861016248450646038) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 14429642899) (lf 1144026463994478608) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 8265096220299510841420) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 792711608869699592) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 140750642249784) (lf 3506491) (lf 3506491))) (node (node (lf 1333122668064743432) (lf 9371954882630858309662) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1044949476249747592) (lf 936833943771676680) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 675618013189423118) (lf 16040943787) (lf 16040943787)) (lf 3211639))) (node (node (node (lf 1543626759) (lf 954870335466537012) (lf 1543626759) (lf 1543626759)) (node (lf 1466515) (lf 9371954890327439704108) (lf 1466515) (lf 1466515)) (node (lf 120960574963860) (lf 138000521789476) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131065) (lf 8707908119275567382548) (lf 8121131065) (lf 8121131065))) (node (node (lf 96217938911367) (lf 11274616848) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094074925) (lf 139650057355316) (lf 4094074925) (lf 4094074925)) (node (lf 761933) (lf 1130534361507938372) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 936838887815708708) (lf 3514795) (lf 3514795))) (node (node (lf 1279072875734794252) (lf 1144050653250650128) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 7822338331541218279556) (lf 9372062994310682837068) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 936823494652919816) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 17180819512) (lf 3260743) (lf 3260743))) (node (node (lf 11611234443) (lf 9297969753449839362088) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 1130484879725854732) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930401964) (lf 8781388847497343172622) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3383707))) (node (node (node (lf 22541129293829) (lf 1135017065582231619) (lf 22541129293829) (lf 22541129293829)) (node (lf 103366241173668) (lf 9371810776238875213870) (lf 103366241173668) (lf 103366241173668)) (node (lf 1108007568553951430) (lf 90170356301860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020088513050675216444) (lf 891809493309505558) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10134659219) (lf 11677319184) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 9150539929242110165056) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 1044949473161969744) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 9076734923155465437220) (lf 3326231) (lf 3326231))) (node (node (lf 417827) (lf 9150368773764572102686) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 9298167937122211463254) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 639588116658765836) (lf 1908967) (lf 1908967)) (node (lf 3359067) (lf 936857581929496646) (lf 3359067) (lf 3359067))) (node (node (lf 95119232770189) (lf 123156577386536) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130493675953225742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 8781532962685419290638) (lf 1990771) (lf 1990771)) (lf 112163272884240)))) (node (node (node (node (lf 1597587) (lf 954870333990141982) (lf 1597587) (lf 1597587)) (node (lf 1360147563759878158) (lf 7822284272944942678060) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 44535388905489) (lf 137998641856532) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975162455) (lf 7674584206371291693076) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11476787339) (lf 1117010368419266646) (lf 11476787339) (lf 11476787339)) (node (lf 516157) (lf 136351119769646) (lf 516157) (lf 516157)) (node (lf 1549304248956256328) (lf 11812429940) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 9445881521099197104318) (lf 8560181045397803286550) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1252047977422446598) (lf 1144019866924613648) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 175926223011896) (lf 116561655005256) (lf 175926223011896) (lf 175926223011896)) (node (lf 843877) (lf 1108015258960576620) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 1044949474571255888) (lf 3457325) (lf 3457325))) (node (node (lf 11745435783) (lf 9371864810638310735902) (lf 11745435783) (lf 11745435783)) (node (lf 110514274869385) (lf 698140414741495816) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425576) (lf 8560181039900245147660) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 900827139401121836) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783081) (lf 9298077842039919706156) (lf 106114751783081) (lf 106114751783081)) (node (lf 8929188018558074372242) (lf 1130511268676403222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783975) (lf 7674728321559367811092) (lf 17114783975) (lf 17114783975))) (node (node (lf 918828891447050372) (lf 810734797835190288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466539) (lf 9371864822732938641460) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 138004682096696) (lf 2056395) (lf 2056395)) (node (lf 1157563659344150720) (lf 1153056754604359702) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1237141) (lf 1135023662652096528) (lf 1237141) (lf 1237141)) (node (lf 97926090784102505085681668) (lf 8265105227498765598796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1089999768121016514) (lf 792716006916276232) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3473729) (lf 1107994367903711288) (lf 3473729) (lf 3473729))) (node (node (lf 11879653513) (lf 9298275992726942973982) (lf 11879653513) (lf 11879653513)) (node (lf 13758980235) (lf 1062934733338279944) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 8559964868217642598414) (lf 68726792233005) (lf 68726792233005)) (lf 3342711))) (node (node (node (lf 10134560903) (lf 1135006070465912884) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 9372062976718496792620) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1130511269615927332) (lf 1761367) (lf 1761367)) (node (lf 17181909238) (lf 9076861015148939018260) (lf 17181909238) (lf 17181909238))) (node (node (lf 95668115988618) (lf 900814488306286608) (lf 95668115988618) (lf 95668115988618)) (node (lf 8389107757) (lf 7896107289032050409536) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 140754334285892) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 7674728330355460833316) (lf 3211529) (lf 3211529))) (node (node (lf 1288081174635470870) (lf 92369580261406) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630279) (lf 9371909876321398472788) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 8560172030501967134728) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 1153030369411907652) (lf 3391821) (lf 3391821))) (node (node (lf 15771984011) (lf 7822320299542938452008) (lf 15771984011) (lf 15771984011)) (node (lf 121510062301381) (lf 1130512367516958732) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735147) (lf 936845489046421518) (lf 8523735147) (lf 8523735147)) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 1008918479804039244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103366241058964) (lf 9371846805035894243374) (lf 103366241058964) (lf 103366241058964)) (node (lf 1108007568553853078) (lf 140754334023716) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224522429) (lf 96767090524182) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220629) (lf 864790088797028368) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 9150548936441364922432) (lf 1581247) (lf 1581247)) (node (lf 15101321431) (lf 1130534362313244752) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 9076861023945032040484) (lf 3490077) (lf 3490077))) (node (node (lf 29140078338053) (lf 7896017198347805163550) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 139652339056726) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 8781316788803793485836) (lf 16577781959) (lf 16577781959)) (node (lf 3539291) (lf 9076843028238220197958) (lf 3539291) (lf 3539291))) (node (node (lf 97318390243469) (lf 138549740404776) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747471) (lf 882790748645785614) (lf 7449747471) (lf 7449747471)) (node (lf 1126035163082014898) (lf 9076689875064563744782) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 123158389325840))))))
set_option maxRecDepth 524288 in
private def p31906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x426438a8db78c8e0cd41b88e111d1619447598db71d69384632386590c9a3a3c7488db7864e146c32086bc8e2b37a402785831b8a06ac0dc90991b5e01cc03a805300a2001c00087151b7e36cc6db85650e591c566f4804f0b0637140d581b9213236bc039807500a6413c1cd8e111d0a3a2c38a8e629c23013c6e280dd0142027c070816702ca160c827839b200637a40d581b9213236bc039807500a639947358c471d2640bc7088e7f8036003c0278583066a0dc40b68dfd050611ac16584c31cfe13842144e7f8036003c08b825d05d6405c1e284e69ccb36bc039807500a605b473f8e6520e209a474c4e7f8aca401a6fec28d08f6094421981169b8b37a46d7805300a208ac6e28647033a37f46ffc3a10b4937f66df86591b6d37166f4822b1b5e160c039807500a601440279063209e36fc1cd85651b72417c2238dc49bd336bc0298055009e410c831839b1cf639d48288daf00a601d40398e7b0aca417c2238e7e9b5f03ac02a8051009e41fc6d78df91e2e058c8494ddd8a1605c26d7d07f00aa014402790951bba36bc6fe822d0afa42640d58dfb051637a46ff85670c9e426a6d7cdaf20fe01540289095051637a43288dfe9b5f41fc02a8051212a37740279097213237ec2b2909b035614ac14382811bd201540288c05180601cc03a813f1b5e417484290731be60b2c6e8907503e6065a84dc05500a2013c6ee90991bf601cc03a8007000206e46e88de90e5b1524365c58d0f361e7436386cb0e1e1cb40c0829b03c60c4c122509780aa41fc0289095180a300c6ee8229050206746f49061064601540288c05180601cc03a813f1b5e42146fd82491fb207f46e8902f04ce425c6f9508580e601d402a805120ba41cc6f98dd120ea15848425095809e058c8499094a13315dc0e081aaa12b015483f8c8d1916013c0b1909120ca08d414082cb212a05c428d8f1ca12f0e9c4e65095864a3c72849c22b01c1424604f823101b1423e31185210b19423600d80daa0bf0024000905ea1170964165508989c20fca0aec6db02b9421e16a831aa0ff160c83f508583fa065a395d0690e55420e3658771093541fe19a804f20fd420619a907f82620dc2817c555001200042248267068640bc14c46a18cda1a8283ec31302e141ee3d5872ca00f401c1e28428a0f30ccc0258020a0ef10cc261507580e601d402a8051009601246e88daf20e7099c838c0070002159432c854920e140261ce902a981b001400090088ddb1f1437647b38d9e1eca605cc0d1816130a838c58d030641be834879aa0db15840258358a0d71e043a7500f8892403a804c1092012126a834c7c50e1d419e22f849aa0cb058c06f5063874240ae2ba904e81f303e416547158aca151c00380012056163405687a103021b46368871481470534051505d88924172830c229044a0b2a82ec0090002151c2b2865920b9417e2a3905d8b1a40141a1500f8156403a82dc49b20160d0a82cc79d20af1eac3b850558142036a80cc26b15851c0e80c870286d70cd41b55053845636f2828c6591ce5413e19a836ca08739dc19a9042a0830cd4820504d8312008281dd03b0e05412e2ee8238a093102c7e6c6d50e0d1b6e36d87028ed33f343b450478b5e17b2822c64d0ace401a821ce772083160c1b6503f8c0e3c2a81ec1d5047608e281dc7d70f0540e60868111004140de0ea8238a06b138422a476589da133420586db0ec940ce19a8370a0630cd42c18370a05f1d243e2872aa05b137421283ee8f730b9419446e78f721b9a815c565200d40a63eb87648ddf1eac37747a78f721e9a813c4dd07dd40968058498a013402437650238cd61a1a810c7c50e91407e7f187848dab1b543b4471d8f961c7236dc6db203b1e0c286501b8f921e1280cc7d70f8d405e0048007000215541a08183202b1d3c3c08712a02713941fa501185ca3fc2807c00900020cfc806c49b20171d24804c7c50edd1bee3c286d38da61bec0a9469b8cda1a6a803c0090002151c1a0858d200b1d243e2879aa00705240a680daa003181c16d86769fff16bc2e94ffd8ae616722d3c1d50b9a062c10645a58b4a14ac2d34ffb8a6a14e42f64ff98a5614b42f6426f84160b2c0bc824b04dd3fde36b87d09feb02942dd8ff09fe71f543e34fe985b23fa27f8c1d504213fbe1df84c29fdb19ac17685cf0d1117d633385f49fd70174048800f01b53fa633384d90c0e19da7f3c6d50dd603ba7f2c73d1fc71f2c37d4fe19fa20c5a7efc18705d2082a7eec3370672130a3f9c7f300413f6e07f84569fb309447ea4fd7819613ec7e14fd583aa0ba41654fd389b2054a7e8c7c90e793f3e1088187048d17d626c86768be717cc29985f481bf037c00a80e08f1f1f7c3a1c3170db31b643a146c38d861e3c2944fcb9f961a427e6c7ad0fb53f2e3ed87258f5a1c92390c7d70e413f2607b80209f8f10cc22b47c98f961f227e2c05d01b53f0e17a8fc186363efe0b08fbd8e763eee3eb87029f7305847dbc7dd0e131e2c38447d58fae1f527dac2e904193ece18d8fb18faa1f5c39d4faf85e63eb6169831b01521d040aa86d78dae1bfa7d5c0a902aa3ea607786e98df61f2c3744fa79f4e28f405588e89f4f02a40578932863f13b4286431d863e0a7c18e4fa5899a0b4c0a94fa389e20bd40af4fa1877a0fb27cfc413169d) (ReplayFast.packedGroup 6 0x3b7c015832b0686111c77a40858b5e1752041c08300020212883c39d0b39440e2d785f08eb73bbc8838ee500aa020c37287390eb643e488151079dde3b9402a80f721f7020c37287390eb643e477b8577065a155c1458e6908c60d842b68ef30b5e414c0ce85f081ef3bbc07b90faa20743cc77b40f79dae03dc778505b888e112c76f905b1c3d319e7f1870481ef15d419a910318ce39a407b90859dbe0e741b640f7805603dc0428341a10a1d2207bc32b00560d0c1a08449010a11041e78e1f0dc6362407b878100821cbc14c825d022d319e02980830dbe1b9437186dd0f8a1ce43c087c30e921dd439786f30532097488346218936127408f84c709e20bd46338ef50bf2188c310856b1b5d442e2ba83350c6a0dbc77a839d1dbe442601590dca20f014c0389109220e3b7a884c1190aea0cd41ce836f08be051c24d811d009211040798116a20f00ac882d0dd1de9440e32b8ef4a1f743ec7775101a1ee08ac87fcef3080e374a87ec1c10b3d41d602a8ef720ea43e287dcee500aa020c37287390eb643e477b90fb051639a287dc32d08c60d842b68ef321ee3b1a87cc32d0ade11841b050f7845a426287ac049028d43ce32d8ef8a1df43bc0308d44a1df43bc878c1b51dad43be1cc806f21de3b942b4832d009e020437287390eb60d8403584631cd143be77280271c3e15a4196804f1dae196485887990f861d4c1b08463027e39a2876c0810dca1ce43d0858aa1d7080c0fa82caa1d312cc1f650e7801a00542a18ef10a8e081476f83eb017543962a1858ca1c740bc3cc50e1880e3bca86fc027027e387a86ec32b0aa2436e2238342a0bf0704763447f866a0e7c82f447d88fa12c423f504180de410286cc43308f5435e0a28e1ea1ab11241a150d380a604740018080a1a3010484f50cf805200946c450cd865a0d8408d90bf0ead432e2b7846906c143268588055218f1e7c04090c58f021b8a861c57f00c60dba860c03921513a8e0b98ea286d30cd41b450bf8f561bd213fc06906d909ee13f82af04f542f6096850708f542ee85d8aad05be282285dc2d5059e0b4450b50b9895a129c185869ca16f18bc0b3495b8086064a2edc0cb019a256a2ebc5db0a5a175a85ac42509ba0fda859c66709aa02b470885bf03de1f3e3e7871f8f5a1c7a304c6070c122be2858c5690b19066e2b0819a889f113c26150ad813202da7a1d0ad216242b47a150b18cae3e227e5c2210cd23f2a857c55d1ffd369632c86571b4906060b9802f03ce0602856c6590ca63d1a855c09901b142a604c80ba9b7f0c046df50a781ba075c04c8212a14b0ccc26d84dd06b9428e106821503ae02e2850c645051611e284fc099017142760a680b8a13710d42ff47af8f8a1eba84bc09901b542560eb8020a0eb41d40414f558ca619647aa509384a20b2a846c57d0a7d421e843890d0c0a2412843c6070c1224fa387c07f0e1e42163e286dea0ff01fc83ac7530f861b72839c01721190df61cb837d176941c666082671859417e01f835aa0bb14fc33785fb0985416e024835aa0a715c42cf505182e640540c2504585e60c5a821c32b068140be3e18752a02f12bc26083eea01f05cc0c050078ae21672754c32b0a8e0e241a04ea384ce152401981829d43151c1c6858c9d330eec26483d09d1304b4283816881831424188869e817b02f400780c09cff10840774e7d89c20d1c1f74e6d8cda1414320869c9ccb0be406981609cc70bcc8434e1185be16fc33c4dfd85aa132c2758de98a1a371e18d8dc58f121e2c3a04dc38d5a0b9c6e0c4df0d0936fe0ea823d047136f633584e30d1136ee182869e9b73112c0a9468789ca1a1a342c66b0d0936de02483568d8f006c00b850701b51b1600586c70d891c5603687149b6b19b4312869d096217fa6d7c50d0d221cb63ea878280130024000905a8e2b0cd423a857f06e11bc618786a08d9715641aa40e18ab606f42d040758a920602003c05300aa01440278daf01c236ec73b822b21323a7c03a8ea10be63a1c003864f0d95001e6d7805301c201540278e7700a236ec11590991d3e01d4750857d035617cc00385670d973a8c34a8ea480eb36bc02980e100aa013c73b80511b7608ac84c8e9f00ea196474340759b5e014c0708055009e39dc0288dbb0456426474f8565000e01d4752416786161a6a03ac327048d001e6d7805301c201540278e7700a236ec11590991d3e01cc03a8007000206e4733872d1d0d03866d780eb00e601d4029805100e2013c19a87151cf236f48298583213206ac75381b91cd23a2432c86cb01c203741b8800f003636f40b381651d5237140a346cf8d9e1bc2365cea70aca1524744800700021b2a38acdaf00a6014402785830e2a36d46dc8de9213236da6dcd06320a239ea6dac7150b060cd46d7807300ea014c028804f1b6a37a484c8dfd1b8636fc2f98371209e17c4320839b0b5e371c6dc8dc1079e41126fecdb51b5e1c54027805100a637a406e80a1013e006c00780e102ce05942c1904f07360cd41b89003035606e4039807500e2051c6fe86410be6312c7368e7f1d2d37a6115822d1b8536d638a8583066a36bc0298055009e410c73e8371073639d46d7805300ea117c8078e0b00a236d4027823701ba006c00780e102ce05946e2cdfd0c8217ca38ac5831b5e014c0278de91b8a)) (q (ReplayFast.packedGroup 6 0x5c2778ced71a8a01cc32c845108be387c88386e50e721dd414bc2971de929e66a280730cb2114422f85851dca0edc196856900aa0d8453c87590ea63b7c3c087c30f3e1b742c690e5010215047789125219d423e7f2831484530cb41144a798056431c75047a1840a092237bc4650ded114687987a0889f114422747b780e616342a28ef48f43351476b80730cb23b9402a87b71cd2437c03985690dca1ce43d0858e8f6f3b940398585076e3b1c23187b721ce29e237bc64f0dee1efe2b387be86870cac1a147b7842e01cc2b4832d1a8a01541b087530f861b7404180810006433c866908f02b203243db50ef81ca01fa873c22b045a43fa847cec700e6439c87747bf8f421efc84746f78e721b9437b90d2a21b151432990b0a20f009c04050dfa1be0202880c069206543ee2d786950bd943ce0379030a1c315642d0505b88e243ea1b6c33506d93bbe19a806d08ea0dba3dec4e108ad0db61b9836c80e73bbc3de8575066a01cc1b9806f06d936be2778dae8f7b3b943de905b1a8a01746e98eef21e615c487050f3a0b63514772807306e63bbc1ba8edf1d8e156482fc1cb0b41416e772838300e51e963e287a48f7b3b9403983731dde0e0c1ba8d451dbe00fc76387b5839602423b8c5590e63070c2d046f58fae1cc4155409b8dea1eac370407380e601bc04d46218aea441a04dc07301363bba2d1c0f50a73112401a8108844f089c16542978896126a04dc0610135080e2ab8084813701ac04d411f8a7217c204dcd451dae3b94027800d002e00546348c651cd2047c82f8771028e0ec423180670b46374c32380e51d8e362404d80b70172080c1a3811704ba0a2477b911f0eb21d4c3ab87810f861eac39787bd0eda1bd431082968ee33b9482f8e691a8a443c77b90f30b4715dc895411f9a8a3b9482f85a31dca39a4231804f00ce374c2d290f31dee11f488f87570f56069c37a8a790192047a2d1ce69009e00642bb87b50b46191c77a846320b6126c3b8876d0f561f0c37086f322191ed62ac8edf222a3bd2039ceef00e6351422e80731a8a3bbc0a18ee50f6a0eac76f8e6900b6118c88086472259440676b8ee50f6a023c734846300b60eac76f832d21ae446c07b854122011ed63da805b0386024401f803b1dbe387c897864708c6446a897c1c3012200ec70f803f1dbe016c19684630aee168c2a080f688bb0cd42ba83a506d9116622c84a908b944b686b911b81ea112408e849b22331bdc39c8774a22718d423e435b86660d6a880c6512201442e29685f0a10b12e425984768f6f42ac6e947b5828639a2114c46306c10896297864481ef00d422480f5068604743a380778f861bca039ceef01ee446476b82250c8e444c03b8c6918ca42140d680731d8e446c84c82290f6a1edc73447b59dee148428f811908ca0a34311825104ae1ed43df87c30e721db437b849b023a110407a8e1f21d7010408b5085844a444c84280770a42147c8858e6921d644b404050eb8c8e31a463286e30f021cbc76381c1213208a414090eb05360c4c124510b8c8e421402980810dca1ce43df910b1dee1194311510b8dbe1f143a4910aa25b01448948dd2a24b0ccc0229124a0131d648048622a22744bc77250678aee167a03bd113035a31a46328ec7226e42646c4822900ee1ede140906121d644e203bd1131d8e43dc779822500ee44b4772911b1dee15ac3238e6908ca3bd42fc86230f6e1ed43e287c30e921db483351139d8e444c0289134a22708948978ee5210a020437287390eea1b7c3e28749210a191c77a9067a0ce4374889511d8e9211243e2876f093d08961129119a26e3622882c5ab0b8144063d98ef68e9f03d408e4225a23a01dc0d68c6918ca15dc0d583071d8e43dc1128ef32202446476f913d0e9e0a0489d82ca8e9f3bdc2b58e691dee119476b8651220a1d3c3c087bd0c4617e477a513d8aee06b40d5822518d23194144913b840644e61918248a20315dc0d681ab22023b9288ed11d00a601440038e691ba644a46c4511da25e3b9488e90858aea0cd4842513781ca3b1c89ad1331ba544768978ee51d8e02040e09119223a3b7a899c22b213144c629b8020a25f3b1c896d101213144ae2cf85a50ab20ec2894c163212d449e3a487c50dbe0202892c3eb06b10fa61f483db0985441e2ac9106a10b00ac84250fb88d6130a83ac04101711d6e3e2874921b903de77780f70eb641d477285770a82417c2d0839d1dbe154477a5075a0ea43cc87d51238bda4486312853ea23f015487c50fba1f615d488f428985060a24165511f8a82417c2cf50fba23e3b9402a90faa23f3bc42a58ef481ef3bbc3ad80f6a22f0e742d0511580a64452887c56f221d1e463e287910a5140263c087bc8f6715cc2cf46118056111c86e86110f661d3a3adc75b0aea06b40d58ec70456374c028911720123b7a88ec6df0f8a1d24882511b8aea0dc619a863506e144662ba839d0ab2168a88bcef5222b00ac86e834100f9444e2ac8edea21f01541968463221e0d82888c09901b9026e020809b03ea02da887c7530eae1f0c3d586dd0dea443603e80030239436e00d80be8eb73b940d68ec70aee44040d540f79dde03dc886875aa0cf15d4833839d1dbe0cac01590daa0cf0cd41b7906720b7110482d510d81061b7c3e287490aea155c82f85a1073a) (ReplayFast.packedGroup 6 0x48606c8159024136ce7d58b149b571e6c81084151d5103de0308ee901ee40c46e8436f864e05c207bcee906de0cb41b98145028636ac6d9805b08c61d3c85f87570452147c2b480f71baa0eac6e7422980b608a288cc5f921ba188c3be874c85571c7c155511588c6443e0a18e60a19f094413a4ee9a19e3ba2886c581035543c612c854e9dd33ba48788ec4a1ff077429f50fda00a1642774c06100e606fc74c90311dd143c60309030a1cf40142c350df9ff2414a86bc57121ab155c2cf50d387923aa2867c3fd00e5433618582caa197415c3ab50c3a1f2118486150c989be1a02863c5430b0d430e3ab9057093942ce2bd90329def1cd437c4ee1a23a1d12733c4db08a9361e26e83ec9ae7151432a858c962b00c477b48738aa20d0a437c4651d9d1dc601f85278ab20d621b7c52700721e54634836f0a4e00e40a180610ee236cc6ea8dd10ad2118c02d8361205e1e640488dcd035a19642c8477180c231a4293803900e602440df87708f6b1d5c85f874e86df01cc3da836e8f2b070c03080908ee30ff476246c184ae03f2293c771028601cc1b785271ae6373c6d983cb18d237442318b15028a36ac2248e111639149e039877106de050c29390a1028a1e5402b807307fa3b746c38e1d065600c404a83cb01ea112419f87470d8221bc4398e1189c2115425c83ee8a4f01cc3b8836f028631a43ca8057028a0ff476e8ee71b0e387476a832b00623bdc2a38659012a03d43a390210d821e6c29385869baf06fc0308e988f2b0ff4733436f9c22018c1b78ee08ee3050c3b887b500e642cc6ea8559214237446eb87951b9542ce6d98c691ba2016c231856906c21d5c85f81450e9e36aa3b8d0b3214201cc77485710ee142ce0a28c690f6a00fc0a1807307fa399c7738d871daa387402b80e7012a196407a802d00c21fc43f780910d8206b43cc85918b22147c2c74c6980c60daa3dac07318d21ed4850837b1ba14286031836e8f6b1ed4031808718d2156485090ab8ae21682850cee900e51ed63da8c6906de01cc1bd8ec4a00314240b44ee987fa0ffc77447b598d200fc3da4c6980e640040318c68a1370efc051509198c2318c261506da17e002a800c07306d631a27f6c5570b413f6636087469f57401477c4ee187260e1c7704ef98a8e162a77bc3cb1d513bce2ae83589baf0ff41fd8dd69d3308b470fc57d035538461c3837b1db936e6377800a98d30e4c1bd8ee686df15d41b747d7899a36e23e5c581214118461c786108f870e1486447c185ba3eaa3ddc2df21651eb61998e1e8f57019c37b4797870244323cac57120bd1e4e2ab90fc8f170cb4865407582e601d23c4c6671c211e062098e988cf7199c33d418582e606120c1c17303050cf6195833c867f0cac19f434586560d121b0c32d06c11a36334868c8d2719a4349468f8cd21a3a2d3c23b0b4d1dfe33390008cef199c33b46798cce19e2348c6690d211d161c68c688e171d1438547018e8a1c02399c78b0e651ce63c5878883a71ce40e946e58e721b92366c7810d991dce3c087728eb31e043ac47618f5a1d82375c7ad0dd51ca63e087288e331f2c38c46c98f961b223afc7cb0ebd1cd63eb87348efb1eac3dd46c18f861b02294c7970a511dee3ca85288ef31e4c29444a58efe12923bbc77b09491cd63bb84a48e671df425247198ef21292155c73505551b2639982aa83a71c640e9400b8d92002a360c6c100151b36366800a9de30cd48614eef8706447a13fc33504fd153e337909a8303153c0c04e8982923a22343c66b0d0d399627d8e649d4706c47514db7866636da6ddc66d1b751b2e19986ca81c315dc0704ee580ce424207ec14b01f917fe33785fe8d3b19b434e469f8cda1a7a1e1c33707850d5e199835686bb0ccc1ae45b98ce216e2341c66b0d051a06335868086df0cd41b7443f867210fa0b4c14902d11a2633586888beb0b842fa435986660d621aac33306a93b7e2bf8eee9daf019c8994e6d861639b2060c66d01813b1e199906c9cd313947f64e1f87c60d626e9c0210a6e06aa191c2370be501ce191814300e5048e09180208def06fc0484297871a1bda039ce6900e6016c772832300ae374c2c18ec7042b01840df822b035501ce1918061052e01cc2c1836c841f083c15882149b1318d433047c5873e413a3a4d0dd2016127a23ac38d08e901ce191829700c6160c8278ec7052e0c8c76b839f1dbe01cc2a382970b060c8c03181bf035608b477985650cb2161c3cd87c50e9231a486b4d4580c6413a634c03508e931962bd904e94f315748924737860e3f6237fc6ff05561e2c39b42978646051414b47bf877e0fca3dbc00f01b91d4e28286f0852f3b940398ed70cb20e0470f8569065a1edc734846306c21d4c3e1876d052d1ede0a183228def00d4750900508e91bce3cf8586864701cc6a290f106451b8e88c811c864735140398399064519fe037904e88eb0cac2a390d488a300ac040432388a2117c7638d4500e63b5c32c8a790646013c02980511cd2374c23a822b1dee04ec3df87390dca020c00390ab1b110c8e778813f08a201cc76b865914f2351473486f71dee15fc23584711d8e31a463286e30f6e1594779822d0c6a19042f785b70b6a0a242618ef9064619fc35c46e39a8a39a4228845f0f321e7c3e187810de61b8c8694ef582b2))) (q (q (ReplayFast.packedGroup 6 0xd0423a4873889a21ca7cec29b080206b46e7c0671b9d047e29a811e9f37009c1c7912c9edf1cec18d4e5f8ac2397a703c561009620d2690c73703550a6e14d8f288cff1584025835c853719fc14d41e18b6e078233fc401045a15f48858401045a15f40d681ab001a06b40908d6f0802348468e8f51035e3bfc0cb819903fa07cc12882cb061617ca14dc401045a15f4703867f1f2643dc0e0806f1f063e6c7b786e120f63e7482986471ea20a6c18982469f3b442c2004f9b824235bc1b9837922aa168233fc4010afa381c0908d6f1f363dbc1b983850cfe3e0a7b7c1211ade01442c78da71ede3bfc01480809edf04846b781b903fe010c0cb856108a23dba7cdc401045a15f46908d1d1f363bfc0dc81ab001a17cc2f8830b0a5a16dc0cb819903fa424a7cdc1211ade00a436f90691f1f3d446ffd1611f391eb6862879f024235bc1c286592161163e012805121dd100620090c50f3e1eb47cd8dff1f2615948a28fab0b1d10063d684011b4e45140908d6f1f1e001e00380829f1f1eb40908d6f0802369c01291450101397e025835a9a3f40bc11447ad9bfe3e4c09083991add10066ff8f93024235bc1cc840087ef0fdc0c144019e5204846b7840100a2381c027822b222110066ff8f9308023bfc2a487ad1f3615948a2812121da35ba200c7ad228a04846b784011c0e01440408d1f1e51100602187ad08023e0c19a9145024235bc04c8069004203cc84b81591f1e020436e80771cbe117c09a811b1d6d3e3e0908d6f00a63adc09a90309cbf01a48184d1f808643143cf91268f5b10047c181211ade00ac7b780291dfe15843d68f8f1f360ffc703809900d203741158f288f5b0e6c3d644018802011402180411ede3bfc72f9145024235bc02a8d1f218a441a68fcdff1f26151c8a2871322823d42200cf9b0802347a893cf9b1bfe3e4c2b2914503fe06e40cb85411ea2163432a8f9c9a3f101c70344058a8e45aa200c1211ade10040148eff215a07fc7944401813210047b791531f1e0f8c05c4401824235bc02a9145224e37fc7c98547024235bc02a80a51f3615948a28d1f01021b748178361080210141fd916a9bff37fc794516d8ab20e9c3d6c0450f5945ae1a19043099e10c41e991698ec21dda836c1bd20d945362ac914ca2cf117c819516184d245826ffc1c11bfd01ee862807aa2cb01b481551638aaa410a8a8c57522a145862a98182a2bf15642bb915ca2b31b940404dff824235bc6ff8da722be03948ac515fa28a235a8aec3a70b41456e0898278a2af0ef42dc514384a20a326ffc1211ade07046ff80230052450c77f4dff9ea2455c0e0915b228a3e6c0908d6f1dae381c8ae80810dc241ec2038f83074237fc07086471dfe0a641348f9ca2bb15dc1b985a501c216843238eff0a823e7413481830e571cac14c515b824235bc02891599dae381a1fbc3f70211455e7c78f9b1dae0ffc70351558ab23dba8a9c3fb1f3545461d0827ea28b45147cd514f8aea16828a5c121070635ba8a3c06b20d945160908d6f228a3e0c8a58e07228e01bc1ff90631f1d45361ce8358a29701a40d68f29045645262c181aaa28b04846b784071c0e45148a3cf93036a3d428a2ced71e51450e0ff9132a28300d41338182a0df00dc1bb818320de42c289fc251060e0a3289ec4a708f544ee295904ea273044c7e35137824e03f289ac1c9007a018483651338ab6065a897c0370aaa44b413387510da2060a896c449068504860908f28a23b118c1bd8360a0db15dc2ad88358356066439b81968eab15840cc41218242381c0a28e5f00c206fc3aa8373223a44ac0488f6f007a00e477f8da702e602541ba8f8306d604c475b8f5100ae099c41a47559bae3e6c0908e0720da1d52895c03f0752024288fc561032d41b66eb8f9b037e01840a28e5f20da369c01c8091073e0e947b78f930aca151c3a290210f363eac2c3506d837e01840a28e5f0242381c04a802d223a0e8c1b5809108be00fc01e81311ede3bfc75b832b02e6015c07a906d023944766eb8f9b0242381c1ff8f8ea23707fc0cb445d80c61172860c22908c6420e8418756906b00d419580f51b72168a3aac4071f051c4603183a5012104867a88121035a348468e87111dfe00f410a822b0a56065c0cc825103fa07cc165830901bd1c460d890c0824306fc09043f78dde1c42090c05d028a397c0908f9302663dbc01a83f7007a3bfc2aa8f5104ce060c38886ef0b4644721fbc05d01220dcc1fb4133807e0eac04841219ea2050c89681451cbe196414b8f6f00ba00fc048839f1f060cb41b981331b4e00b475b847d01ea08a402d84630eaa1d5c41a86c5217e08ac049812087ef0fdc860ced71f250fde896813321820fdc7c750c1a1823e0c02e83a30ded43062b4911a826706fc88f809900720174048837322563bfc2a490c11ede0ccc1cf8f830ad2162c3cc902f04523adc1158132a18344ac77f805d007202441b9911f218244b62b18214a25700e40ff81970a56085288fc0990072447c77f912583fe02da88fc1b11ea1430601b85490b161e6c81090692086403c1e281e32181446e88d902f045244760a18eb6a237151c3cc90b11f5719647a84ee98a3610aa70fcf29045e44421fbcdb31b4d0fc61f884ab07ed37464a28949090624f26e7c2371c3d04ce010813301b1) (ReplayFast.packedGroup 6 0x151c2a48c870096315258ec04b009231547518c18907f052c0a6853d004118961f08358810b2f6c260814b095e053404280210666321c3128c8f07de0f2c1998c87095e12f464f8453088e21ea312cbdb029a052c04280210666321c0188335191614ec4e28557058a0acc1ba8625041631542ea8555078a410c3a886e5107e2e9c51b8c80907f052c0a683ad107e02a43f94a3780aa21e60d780808c4b038419a8c8b075a2e9c02a8333190e0dd4018814d0292477c03e80e501b62fe2308c14b029a44c2042c9c5002628dc0d680850aae0b0425e85770b42167c1d08c8b200616a42d785ed0a7e17de31285fe8b532fe42038c9a810b02146438b1d174e0e3c51b81ad0046004c4e2855717b6323c80b83cb0aee16a42d790d70a7e174432385f70ce6327c2a886108b53321c1958557095e0b0425e8c9b0b3e329c32d8c9f08a617fc6518551088e43742fc853f0ad621e43a385a90d852c764e28085146e06b4643803d0076306415982c504162f6c25784bd0892115458e8c8f202e0f2c8f380a9125d2c762ab84b7097a0eb42d085750ae6322c651847706ea118458e51df871e477a51bc085190e28dc5d3838f00462f6c00391df8dbe40848848c9ea20f101c5fc4a37938a155c51b83ad0aee1cc251bc085190e00ec60c8449097a12bc22a8bdb191e405c1e581c313cd1b2e3688528810b27145ed82c50566012c01f820b18aa2e9c7cd86cb0aae0d2c1d3839d191e322c1fd808519351b2e01f8ba70092012c62a84af097a28dc1f084570d9528de0118c8f01d60e5404186df20d2327c8b08c80938b477c64b8bdb138a321c01f8ba7220e0dcc1c18399146d441e01f8ba7009631540118f9b220e06027cdc1af190127165ed8c9723be008c2a689c503ce315401e8047174e30641c78f9b0ea21b94054807d00aa014c6458c35026240c251bd1eb1925271625784c106760fd45ed8c97079e477c15982c5042227140238c19067612bc25e8a36938b12bc260833b07ea2f6c64b83cf23be008c15982c50422479c5d38c55079e153464081af0302271438981cd20d6410c1b9837923d740ac64551e798aa00ec60c91e704ce32028f3c2b3058209d45064a3788aa112451b407b80f61c4a8f2d1e5009600fc5d151e5975e00f462e51df85660b1410884c1029612bc0a68c9717b647948ef91e707e947a60698bf8a3bf31540f3814b029a477c1e78c8723cf0ccc01051e597b6325c15982c5042213040a584af029a41e401083f5190e0f3c42180a90fed478e0a5814d032e14c401051e185ea0c628efc14b029a210c01051dd89c6476e1758684a107118484190f8a3b3160c0378e06a3af02bc0aa51d5891e124449451d392764746248894ea39f0ce419a84788273141c31a813b08f5045608a8458826b04d409c8020a39b13bc33484cd0e31472e2198454a393076c11c51c786660cdc1f64fcb83a203347e551c587720ec42ba90329f970bec2f38fcaa38713348dd51c1883613b48dfc4cd237646f680f850c83e312e4259847a83db07c415081eca3770b74054815486070c0c18886bca3733d846b483791ee546de2d883c2a3370b448cd51b58c5a141434e51a98c8246a28d9c30f0d3d46c62f38220862f0c5c7d8cfb10d1d46be390821a8f7707443dd51ad887603f28d5c2e7204546a6098828ca34f0bf427e8690a34b157c0cb51a381fe09e2825c0c320951c9e3938220a343157c0ca519f8c5e1a72393c7090e4d46760ca855f0d11466e0e881ee8f1313543c443d387760f4a8ccc5010d41465e2dd8688a32b0bdc8bbc4f522ed464e17b868ea08b0a3c822519185b6183c33b518f89be0bb43528684a31b0a3c18b518b839e0a228c4c25104f1461e2ae835aa30b0c5c7e88678a307115c8c0c4b907e545fe176917d8d5e37028bdc11308ad378e06f8de2a2f310dc07e51778c361a3a8bac20b22e7157c0cc5171830e09da8b7c43308f145ae03380209f9b3f3420647cf8f9e07aa8aac2fd1f721a3a8a9c57f06d1452e2dd8210a28b179c34847698d221da42065127857e083288bc43308a5444615c820ca21713443028676a1df18142fa50a19fe619da840d00d07a1055e0838156a01b1d8437e4fc98afe35127cec6190d1d3e4e1e184c29de7114c0248ef29f07011c0c94f51823218641464f29815e25a277fc6d5081539fe2ad8194815b02b406481611cfe387e37587069bff112401a900d0685369e2ad8d6f807a065a3d6c3a5214110062ac911686db4584134872a853700dc8b0901521b904867a8829b0f5a0db46d38f9d024235bc70f80808537100414d8dff1f56452c7c14eb780ca3f2207dc0fb004137fe1b98da71f3a04846b78dff01020db61b690ef02423adc6b74dff86da43bc0908d6f1bfe3ade0148eb69bff3d441b690ef1bfe3ade0de8efe9bff1b7c8348f9d1bfd387e36f90691bfd369e200836d0ae204846b7804f00a6015475b90811f050db61b687ad9dfe43bc0dc8f2886db0a6c0338f9306da3e0c70f8da7024235bc7ce838500523d4400385491f3a1eb270fc29b1c3e10021b6c29b080201a41b68da701323e3e11b80dc86db10042bd829b00d20db40908d6f00523e747c791078e2643140034f8f824235bc0148f9d1f1d001e0038080a1df0a6c6e78400a1db1c8c1104fab80d231921a0c027220e)) (q (ReplayFast.packedGroup 6 0x34622a9c651210510062008d07005e036467d83a119d20eb45df837307ee334c68c91090e8e40bc7778d1d0e9a415c2238cb90cae126c231855288030fdc669802f01b233ec0a584b7095e12f40a68401177e0e8c6748d1908a6111c2c780890282008462491cf23f9163e06c8cfb005e10045df8d190ca60fdc66983a319d215a42a3837302960acc160814d185200d489682970e8e06b481782291892017c010853104f206622a9c28b1891100690d83f700e21614017835f07690fde06c8cfb07ee485c5f343f781b233ec01783a9177e0e9c683858f01b233ec01783a9177e0fdc637814d029641e4012839b19d201541d38d070ad20dcc04086dd205e08a40358c4887ef036467d802f07522efc01280d919f600bc1d48bbf074e341c0d98549073633a43e1838b8cb232e2081c55304da0fda080c575080100be081810119a600bc06c8cfb00de01846748bbf070a341c2ac857722ba070464b4103805e019c604838b177e040c0808cd301b233ec90b8be701ca0684469438b80c200ba081c02f0206163c1c58d068b1f06d465c438b835a040466980d922be33ea080cc97005e0404081c061177d040665c8101036a06bc68380e118dd0406017802b0202013c04086dd205e00bc0358c4900de33a425b84bd08c608a423c856913c20704683410182020e3c5df4101805e018c1ba8ce8805f0e2c683802f19a60e348ac8be70716341c0178cd30206400c60480950a8e00c419584af09820fd416282b30b1e2efc07289210fde084c023818f185224040838101068601447ec458f820600bc66984af098245641fa8be7058a0acc25e803b007a1154614821308922c4c0578a2c8207400c0178cd30716341c0a5814d1812040c1bb8ce9066a0082081c02f19a645644e28be7029605343f980e5177e02440d681c5028a32e4637912f185100be0a5814d066600848ac8be7029a052c83c8c6f0716341c01f8049177e30a40d9921306a6400c604839900a2039404a802f02e6163c3f889230dbe040c3625213807e2efc1629159056605340a5907904262f9c1c58d07200630240728399124145661c58d0701b233ec90b8cd322b2008c01c804300822efc6378c29036611d406c8cfb242e334c3a886d1242632e28acd159243733a490cc3350e1d45661c58d0701b233ec90b8cd30a8e053464b921924360f148ac80b703c607fc637803722c61d44368900f035a06cc8928bbea2b3486406c8cfb242e334c2a380230072010c8218bbf18de1d4402a81b322b1486e90c80d919f6485c669814d017200e40218041177e31bc614805503660d0290bc045242d486606c8cfb070a0ddc5df8cd30072485e1f1909ca41f0b14159814d017202f4021820c9a2b400c604438b81b233ec831838b19d22efc68a920f22da334c1bc802b084e0f1464b80d919f645b466981ad038e31bc65c9163202a484a907cd150382271268ac0d919f6418c674814d0292485c9078cd30ab245742b88d15080e036c604520f81b233ec26084af0676483a90bc0d919f60e2c5df906319d212bc25e916d19a60de48018c09080e34542b885a10ab634646378453088e32e40d789dea42715540a6900f2282078c6148041016d0e2e26084af07164494099920f87ea109a892c03901210e2e16282b3029a07240e58085041a00e405b40d9a41e2f9c1c5804506660364387c14b029a01bc01040d999d203641fe8c088717104425784c107da334c06c8c09224a31bc9078be7242242740f18039177e03a41c580510e1e06bc65c470f8aaa00dc387900e81b305340a48c97242601a406c5213992e05249099215845e037a909cce907f63452908c4c1095e053405e80b7008a0fb2892d20f17ce010c0a69125192d483e052920f181205340a48067138a036611580d8a41308ac904520fa4222efc0528061138a375c9075211814a484c042806f2421484e9078cb9004a0e5490981ad0372163c63786df20d2458468c5213845a302c908c3fd19d1483e1ff8d14a41b0dcc03e520b89fa05828f1c04723c548260a6814901c7019c071520789b20b8433c5185991e0fec6454c0b80de4522603c4d90cf12f8638f873e97a713648c24b9797a62e5c07280e7176d2e5e5cb80e917c12f4e5cd8bd301d6301a601c4c1096e12bc25e8c0718160fec60151e9829205c2467d1e9119d36e66dc8108a40b16bc15d82c10aae435c84686290519480e3168476a40302145ed806717f203940308ba692e303344b84ce5a4020e346725201998e0e046674ce586ea3392312c55d007e0ea431251ff866a12dc25784bd028a050c22a8c1d08f230e46558caf089247f6231888ea3f7032c5e951f9826218d414651f782960534199803f0041248649080af11bd47d615982c1037a39fc8f1804704f147ce1c1838f198d41fe02a907f1ddd47c632d8bcea3df15e487d4007804a001a8f3c05506c12c762d7908c810b2f6c0428c93190219648f38ba7004a06d41cc80070dbe431481090690f3e2c741998335190e322c2b48ea0963b2c7464390dd193d2c760a5814d163a00828f3c085192632044e291e723de19640a5814d00420ccc19a8c871916151c0a28143183230d42318dfea3df00fc01e803b190e315460c81b1225d479e1c691e706e60e341c991ed990e323c8f5c55d0c49479e01f8c86a263) (q (ReplayFast.packedGroup 6 0x2dc1e281e3041231542aa877c8da30e2c3679184804b00943688bda8efb410c80a900e8b5316a4074806717f116a602a807f0dba0ff48178bf900ca16a2387c38b191e00bc20286cf19161c3403a807106e20ec4387920117b600941fd907f1936328c3a8c57121f6329a387c02f080a0fac84e438b805e10143678c8b0e1a01d41b8870f190e0e2c0158c8b00aa48048ef807e8e1f0e9c8f5470d86e60de41bf91ec8d9f0cd43878405801a02140228c87071e003404280411832010c62a8045190e0dc48978c80834b15548a04075805e069403a837314f21b3a03ac07519250d06021802080eb069403a800d008a01041b88c87183210145fc8051068110160a4909680eb48640d28371005e05346458055080a1b4403f86df204241a403a870d017e01140208c87183221cc64f470d878a0f941f58c8f1d52321a03ac371005e078c104807518a91b460a6877c880b0154017814d0efa0dc4017814d080a02e41c580b7078a0fac64781e30412321c7548c550ea21b4403a44058ad22e540528371008a010c8988c8718aa1fcc05e81e300ea1c34389902f20d60d8482183bb09e6105420247f3808a321c2b48371005e0f946478dab1df11df6011802b0052321c62a83eb041202fa0d2c08500ce06922d4cc350f16328a23ac5472085069604281a7010a1df40d284750b52440c01745a98b52322a240c64109011df690083710292233c45c46cf99260e44643447580de02121b8c02f06e211d43118183174d188e64981b5190111d60d6855708ea061404280190c4615cc36785af2246435a367cc9b035a11d40c2808500de322c03391068c47188c0d68475030a01ac042462385760b0414641858086061223ac183174e3e6c62a4371805e11d40d687f306e2188c367877c8fe73a6400c806b24090dc60d683710d9f013c00687f286e3155c0d685770b3e482431186cf10ae01bc1b84857898212dc25784bd11a51b3e2ab81ad0aee167c1fb9209098212dc25784bd0d9e2fd442b8c7b0ad6191c1b98577066a01bc1ce90330e1e317422f8023223231da367c4b70aee12f4367806f20662486098847a8d9f188c0d792090d9d234e36781af17ea215e20390908efb31cc0d78cbc8d9f32bc2038bfc8c47155c0d685770b3e191c1fb83730306482425b84bd0d9e2e7c035828b21ee2f2c5e1856b0c46117c23b8335073a1c3c5d7802322322f1a311cb9b0aee40cc5d9846121ee2f0c2b586471766016487c87570efa188c2fc8bc68d9f060c0d681190aae15dc2cf82bb058247c4146458f8096013a23ac02f0306215c2c784750d9d163e5d5858f1775215e0d687fd8abe013c1008047032a0acc16082788fe708048fa4205829a08123f7c57d045a440a367ccb50366316223ac1b508e9163e0d881b5174511d65dd81af18d50fde2bb8fec840b081405b41858abe08240cb4183828605140c283f7029612dc25e814d08ea163c1d683ab074a11e403080210d9e1fbc25e84af08aa06b46098c3d089230d415982c103051b3e25e84af08aa06b415982c11846331c2248c8b0307060c367827504ce215a3f7c4bd095e11540a6814b00c200840a48463111e1ff441187ef1bae3b5c0658c028fdf30642248c868d9f060c76b80f68b1f0fdc3ca44758f2a307461c814b096e12bc25e814d07560e9422a8cab08f232bc2248463111e022401043f7835a155c2bb808d0b4106161fb8039007a00fc01181ad030a163c61c8c1d001a00e40428dd7197a159401f8cab004611d41c68747205e01dc1148caf229240c4115845f17fa1b1602b874e8b1f003401e8071036230c460a91e50a8e19641c68dff08be118c8188c60830b0acc1608275188a309465a8c6b17ca03d41338ccf0aaa309425784bd08aa14e422486cf120a1c4c054818487ef06b40a582b3095e0b0425e814d07ee309465a8c93030609d4635826700c247dc0108ccf08aa112442b43f7835a0fdc0a5814d00c247dc0108085066a0e2c200c3af01210fde0d6814b029a060c1fb81b100c247dc8ff802087ef13040a584b7095e12f40a68c31182a01848fb802108aa317419a91cf089247f4848438b87ca42720c1c03d009d03662ab914e810715e42f8404f84024692017c0d919f600bc0418c6f009e2efc1d68d07030606c465c4183805e036467d804f177e0e8c67483ad1a0e0fdc669808318de15541b9818320421e6c1c590b0830700bc06c8cfb009e2efc1d18ce9075a341c1fb8cd3010631bc2aa803706e6052c1a1912d088230a401d811704ba32e432c906e809f013c67483f719a6020c6378037005e0dcc0c18a371971060e01783f719a60dcc36f902122123462027c3f719a6020c6378037005e0dcc06c8cfb0742341c0d9804f01021004614808318de036467d802f0742341c0d983f719a6155401b837302961b7c81090690686410c0c180750882097487580af17cd10060418c6f01b233ec01783a11a0e06cc1fb8cd306e60d04027c04f00a23452041c3f719a600bc1b980d919f610040068023008600f402389c5177e30a42c78ce90742341c3a286c50ea21b9403e808300a206b48a4822b18111b16200803d177e003402186c517cd163e200803d177e0154006804317ce008c01783730b1e01f4362c0e51a29163e200802f07ee334c0238c2900460dcc36f902110e6) (ReplayFast.packedGroup 6 0x25e04b914105aa094487c82f712cd48ce17a8da6a4630b547eb4daf85ee36bc18d522f825e0d9423e522d8e763e767dd8da692cf0c6c183873b0e7a3eec3ea8fe31f3a259c27e8f5197863d440af4f9d8e761f54183812b1f3948ae25484b907e948a60f4817904f5489e20c80f0a44b050c3868170812f43e48a082f7042e025a825d1a72096482a7cec28d09f23e72911c3cf1e5d4886052921f8cf23fdc3be521da3d21cda8a0ca971cc61cf47f191411b5548163e48fe305d213645df8fd30efa19e415f9204a28343e417b82d506361cf48a082d505ee0c6c39e87c91fc60ba415f84d91fa61df49028678a1f343e45c3521b8ce20764165521385d247c60c882769d5313f475445ad85aa3dba091c1290245025e16a831b09b20ba40f1873d23e23f8c3e4877d0e1e17d433c80970a9616b2904c05d012143e6339825d0d1643e2902c0ff014a16ec7e751ff828a09ea8fec2f30446318473151f7832209ea7f3cfe70e0d259e64b8966a3eb0c544f9cfbd02bd1ea64ae91a913e516b62d681d30f5217028f8c73d0e76199c5df91ed84961bd28f5c2f902c147960a582531fa9477e26c82e12346054a890c0d72241475e0c7810f04f546a606482f919c1469603380dca3473fdc2fa519ba336464638f86fc95031c3c5405185831e427a8b8c347239545ae5df8704a2c701ac0d5515f85e6398c8aec1d1235e1cea8accfe506353f0606584fb1f813dbe7dd8f6ea2ab09ec5f28458a28f1c2c21884cea1f32b2c87c9146a29f16bc106514985d20afc138820aa28f094454b8e630e7a3f8c6d5914185d22efa10ec5dd14a22a5c17981d11cc6318410e513184a22efa896c1cf0595448e31788ce9f9f3f3c13d5001857e0ac41629000a2430354010511f8a620afc15881db04f209dc023911d8216008288dc13f04f144662cd8664a1f32e1c87c8acaa21309542ff5107919e05c287fc5950cc143ee13b8279008e065a87ccb9502e143de2cd8660a1d709546da4cbd997a26c286dc679197332e43e947538c5a1d4a83fc253004140de2849036a0df3f5412a853ea06f04fc0b45031915214fa80ac4e1068e32ac22947279cca0be43934bcb85be13542df86790fa21b5c5e54d078c7e341a807c4af098248441f95001a1fe0b2a7ecc04322653f2e02190ac9f3701a41da4f559fca0c7277cc30f206d3b8612a82ca9d5303240b04b378e1e2cda63dca99019226ca13ecc7b04f9387e4e58e6512b925ce06680cb12e5381e54c8e65136517ee2fd853e9b7310a47924db387720ebc03190329b5f1cf47f18dab992e29426d3c0cb09f6058268ec8cf0106030268cc50906221a8268ac5eb0a7d341e31c853e99f713dc66943d3882a0f4a674c1d922ad339607f845899c313dc0b04cd381963f0a667c5e922ad32f6065816099731b6418d4cb586120b2a657c043223532ae25c83ec994f0d1c64dc11308b1325e26c91ba99270944647c12b0519321e1a38458990306a429f4c7b857e084a63bc27104251e46300879098e7083c10981d5048d31be0bc81ec8c6718a4319853e98d7092c13c4c618e421cea056c2f9015931763348dae8dbb0ddc36e4405873210121c5c1bb071528de1c18a3698b306f48a34c49871236ca622c38d1dc130f62b290c698730c2c8d44c3189f23f2a614c4fd22a930961749170984715648ae4c1d80b644720e9c17503a5306616e8bca978713f45e14c1585d61a0a3bec2e10ef9304e01b916287ef07041fb4c0980ba400a601c4d123212ff61c7910890e700d443947938aee1e4a3c5c05b0f152f9e3268f5497cb012c88f41c98392369a3b8c3ab0ee10dae037836a8337012c0cd4bdb85fa3eec3ea84fd1786057c30c811908f52f2e26b91d6978f135c18c8fe523ad2f0e17e868e977f0b8426c8fe32346054a5d5c2eb22b52e8e280830b0d392e7e16883149737134c8dd470f89ae1c3a5cac30904a204ac386828d046e18bc53cc6bf018128b628483110d4204ac4e2cdcf0e1924960b08e1f01e1234e04a802d1b711cb6396868e919f1424188869c899f0eec26784a49173129c258917a90af371428647fd857e0abc0c3820c8fe708e404c916a8f870b54885477d89b205523a8c62d0cbd1a1e2e786868e1f02ac0aa462b8c564482386c31120011bde03086f6809f00f40e2804e87cf0f641f384c28dbb00ac2a3856901021f0c36f86dd204240bc1a1848723cd1b3e01485490f8517de02090db21d510162a391090ca6439a1c5c0610b02381a1a0c14b029a0d02102c57b0bd900be01787fd0049017e012802f00820812012c02500be2e9a03ac07519c20e1c663407586ea0dec665405f8d9e00bc02f837300ea021484e85f707d6101203ac08900bf00bc25b84bd0e1a0214900806300be11e403a8c93191630d41c5846312490e2e67286250726323a03ac70d010a00bc03a806307151c3601786cf14f21c3490c802f0bee1c3a2d4c5550b511c3e67284048e1b1b3c3ca46d1828611ea367c00d007202122fbc14d041202da2d4c0370ef9101662a8c87006e1fca1c5cc8b193601748834371803214fa03ac0190aae16bc2b8853f0b3a17b416084bd0bed0096202807506e200bc3678c8b0e1a0e2c64780250da2326c38780850ea216a2387c02f0e1e009420286cf19161c3453c8c870fe70dc4017814d0172))))) (q (q (q (ReplayFast.packedGroup 6 0xca2071c5370a7617b2035c06b01c608f4180866b034e22a45fc4e1f85d2063c9294d758afa17ba071c16b01c518467dd8e1e81c726c4071806b0d4e0ba43438a9723ba39b45b08b47249a2dcc15191a909ee451a071c0e3064e26c454b8b8701920be475487050e0e3f8c392806b05d21a1c5a3923b0e1d038e4d882e9191e0c845c3825100d619ac17482fd152e032475480e30e0e0b2c3928ee50c21323e17f8328977f02ac0a848ab85c21c3a41bc61b185120961708fd280d7487458082ff00d51ff621c86272211188e90e8b0080d74874580806b170a188c11e87fc8c4701ac0d388ab02d60ba411e8329170a1adc336873717f248048018531106e20940528ef920a6188c06580ec91570ba4035823d06521aac0b58b85034e22ac338853b17f122ae12882e91156446c14648ab84a20ba430c90eb104a2efc455468d86ee358a2edc2e109b2487a0f9d1451aa101ae90e81f300d60944612406b82e2094453885db00ce01ac386828d160e186434645db84a206ac2c08c8e83e707cc5c287fd03e62e140b585da974f34dc6ba80eb1bbd18465fd912d0435176e174832922d60944308828d0bb616040d5806700322e9c7ef92130b3d3f7e4b987a99a6e3f7c6ec45db8c3209443d485db12ba190461489fa974f094417490eb0c6a196c90d87a90c462e9a308c25122d60ba4035813f026204940d582750f5214dc2bb818f212a18441659221975232140da8c94a2d70184128925ca13334dc69880e71a993f7e0da8de08ffb309426c82e1057e1ff47ef85bb24411ea68b587a89a7b25cc06f8dd89a77414c2cf85730d41192e17c80c91d5230a4382864b0f9217d23edc16b01bd07ce3ed925b04a227dc931832703e60a342c081ab0032019c0308d3c9a6b34d469c81b11a7534f612882e91a7a42648f8859ea133094417490eb243609dc0ff8c11a1323042875c25121d542665e780e517dd07ce92d83270fb627dc128806b213206ac0a181f29c0b331468981b118fd07ce174813f04ea063c0f986110596331468981b517a137c614589c49a7b25cc69e8e05036a37c25dfc2fd09fa2efa374c59f20a615cc34d40ed8efa1ba4076526382d6496a930c2710595497e88190a6a4bb06ac2c0814305191a3617d868ca4b71f6c123525981fe051a346c5e70d1943ae9098632977f1a3c5df87d88fb748741208b008d1b1a343ed872521d5495e2ee869ea40b0b8490252538072082a5fcc73723ca05340129201004216ec05a920e81c705340718bf8a4870184886523d9fc60542913c3730b194876189802ea0df0c3c83750eb8bce43aa8e4c63502760a328d9c31b0e761f5487c519789aa0f3433c5183819a489a875c0cd044531be12892130e6e19bc637499789c2460a12ac73d1cc507e616a867681071904350402f805e0b4c04182f724a60c6c921873c805f494c8eb8e6905d607e40ea802f030e309411d82b704aa1ff410585cb0b8a02e484f801d211a4722017c1f924a60bac33582510e6e09dc2579197005d07e69298e69010607e40c391b304f507e6929808305a60bac12882771cd219ac17b831b0e761cf47dd8fe315023aa487585bb03f200bc1658309132d43ae175825104f203fc87551b3822603fc16982f7063646cc39e8fe309a62cda8d9c2f724ad1b4e369873ca28b364c0728de4932f1c3c4cb50eb85d61a24262815298cf319c7544c81830e09ea637c7370ce232025bbc11304f5080e39d87d5012f13e4347408381062ddc92c80970406295c16882eb015231bc39e825104f209dc52181790dfa1c7c0f482a5063531be05482d105d63f8c38e9145148631ba04bcb77012e48f490e420385d61a8c60a8685094e13948d990eb04061992875c2eb0d461a1425391b3061e17a42f590eb182a172c818525996ee020c04b8b8d061e0944317828d025605c292ac5eb0de141be2f585e920dd2dde041809704a22ddc1758bab04f203fc92a8a9d16ca0b4c17984d324af45640a952558d4618bc85c868496ef2e3454d830b187218bc1798b77051a04ac4da80c923521c1c7dd87250e76086c150831aa4a7025c5c2523b8542086a91cc9731be12e5606491ae8107025c91e8083172a2e1c12882eb1f5e05c28d2d15917353ebe183814902560b2c118870c972b09445c68b9518720b4c4da8cfb16ed020e1288097247a48e45d5923b1f5e469412882eb02e20c2c0a480c1119e0b2c2db8082a477025c91e9239234a0bac343923b153a2d34928c2d305e6493e8ac870ea477469491d8170a49b2a5c5b989b1168e46a4925cc670e1d48ee128812b01821c346128dce9f8713dc7e151a58d7a05c4185825105d6052409582cb0e1a027c8d247a98f52272a91cc251012e48f45c68a9b061630e416982f316ee47a491d831b05d21cec1658fbb0e42073c91c52498b921a22923c5eb0b023462521c0ff0226290a922c2eb0d11290e0a9814f09a602a452152438e3a3f8c1758a51247e02a48a2811318dd490639e8fe30e1e39a45a3523f94a22e6c5b0514589ca138c8a24c6f8d1209ec2dd8c6ea47b19b43358b8c9f5f2a7452b8b6509a63eba91dcb8d1536295461c82f303a22ddc18d873b1f761c8491cd1a9136a48de095870d246b030c10d4bc785a62f1a8a2c2d3166e1c3c5cd8a38a2830b4c38750f989f245124b3c70f1691) (ReplayFast.packedGroup 6 0x45e2076c0ed064e056c17f826f136234541528b870d562e0c149903e864b05ec52842a58f521be46d5426f81da0c9c192815b05fe0754152866d0d5600bc5658b8305b60a4c7f486070f9a1f4439486d70efa0294900826e854b056c0768327064a0bfc152471b828a0ee2152c9b10c962e1a076c0ed1709088e6c9895b1da103b60ad80ed047a294468a817b192e1bf438f86f91f7602a417082a481db056c17f8329055e0ac41728f0d005e1c6c52b80ed00e2088c4da924d159526d611b90b68447088c88440ed805e03b44da862f216e0a3411b81431a6d0a960f482a51b4e26c252bc0cb13611c6e4d88acf18ce295c65a871a98cf325c37c8fbb197a2e1a567c0c30472177438d9267170d29560d98f06936b284c1498a528f533eec3ea8cb5057e412a38dc2e1005e1be43e38c971fa617d41358a128c9707547fa87d90e0a412a111ce7f0f51056e0b58b850e3634540ad8a97064e192c06f9238843f088c152821e8c9739b416d89b121322dca0adc15b152e25cc5c380df0be6179c6f7415b9a2a2a5c32589b705b626c48a58fd321f609ac0ad87030be926ce31a8131181611f238dc16b005e34f46338acf153629544da82d91366074406482f9235e1c6a633ca97228a319c3558b8324163452633ca97228a0bfc19482af1cda319c6f589b1228e294c1498f0c9bd718bc6f590b69a7b2e1417f82e50652345454b912d0d5634f4926c293170544b635b912d1a79452e4db86f90e023eec3e98c031362056e064815aa25b26dc4d8912d014a0b84064914b1fa643ec13585f50f8e3eec0add1a91d520584926815aa297032437c870122963eec3e991a902c2056c601924d96f213a408c8b650c6a4362896d12d0ef9482e1498d3ca2970b8426c86f90e0232d43e982bf229619e26eac1af1ba9468e81a84b91cf9319e0178a651426319c4c091a3192d37ae1468b8b8afa458a4d9c17b24ad192e017816b0c962b3c1498b888c970b843258293153231ec4d98b8b136e37ac905464b805e29945688acd0c96260290fc0ff1f8d487613685f4a347074490f86f8a1f70b64269810702a5288e51190fb16053fd617084d91fc61f247fa504b85fa412a87dc60722353fd63be8ff50cf1073e13280a50b761bd40e782108eab012c3aa5099a35237ae3828d9b9fc61f247e9826b0be9319e0178acf14ca26045098ad1136e319a6c8c2d51aaf493418a4d31860208f41944d15805e2b2a5d5c4b307dd290e19c833308a5185e021804104e9184e90e873a8a43185c29086128c47365c6ab80e51bd507ae16881ea844f17a468a402f805e188a05dc279008e09da035c015001a02ea017c02f060243ec175866b00d61a9c19482510d0a0c0425384af044e36ea035c02f033a01aa0f7c01d002602da035c06b21f60bac1288a4303dd257627e82fd02bd07be03590fb05d607bc93e909883df43ec175927d00d602f40f78d8d064e366a0f7c06b017a43ec175825124ca2eac0f7816b005e0c043359281064e480469882cb039e364416e91a30df21bf44ae871f035e07a26c8c06b1b22294a940c2eb04a20c043358329235612bc830527f85d649f62728688a4f70bac6de5265828a09e28b5c0390ded32f617e920a83df05ac87d86b1170e01ac87d82eb0d0a139484c8c150b7647748b582dd23461be437e8fbb0e3e07bc15289b109fa32f288fc4e107ea12e422d4c1386e6304a29ac5350b3d43ee5c28623005e447c11f832705c6094487d8b8322d64994302827902262d8287dc25100d643ec13b855b0cc949e61b183b6a4ef10cc81ac347206949d635d8f0ca4e71e3c348495d93f632d44ae52718a0a1a827dcd1a705fa13f47dc526f8472019c84b526d80ba425a935cff9032d478e2af85d2a23f188c128802f06020b8c035827904ee043c09f8145034e067414690fb23c644cc88f8289244227da934c43309c20d1c22952678faa469a770c66f1dc1499688d8b84a0ef138483b5099815202ac51c41e1813e07825d3d099174e03940748d8ea4c7139434252538876130a8e4c2d10635467e18491c89ea325cc06f83271bb132d627e82fd1f761f547a84b058616467a579c2511969290e13b855f21f503c603880f0805f2bcc175802f148602a40e882511609290e5219252805f290c0174d919b1a195c6c8521d8faa2f0a8c8d19103dd2bce90e8af2a4bb0bdc18d4b0585ba09dc13c817901fe2c1292dc2fb21f1495e05491b183a207a2582d111029d2bce0358a43160a29c451182df192e02a40e886fd0e021c7c3e981e902f209ec0898af304a209dc15691b121de2c0a914c12b172946c664b86f90e42074409f91b1160e2e56317828c94872a5c0b589b105f245ac0e88b951485487e064921e948702a416e806b0df21c6c5219228805f00bc538525380d600bc51151a585a60bdc8d2524d9fa217d28d8c2fb019a46c291dc4e107d9487e17c8fbb0e42058411084e924ad468e16e8b9b166d45ae0358a50a28f325c37c8fbb23522dca8a2ca51136e26c464b912d8df23eec7548b86a237468c64b5111a32207a2392c7070e4a086a076c0a901d9442669b8dd9035e372a633cc67192d26de17c82fb136d34e60758d38a1d71be417d8fbb1d513f7e2848fdc9df3105406680ee8ed313e43b44ee59d521c243ee90f880d701ac3114bf9a222)) (q (ReplayFast.packedGroup 6 0x6b40ad4a9b85aa19e2543c3c9162d2a062bf905c92cf074416b86c88cf70b6c33d487f85a63f5a343c2ed0d0d056e0ad89f6909b06247ce473fa496369a308c2ed0d09056e0ce815a87a70bb4165415b82b627da155c0a501fe16ec10fc7bd03d312e40e7415b8c22056c0b841c5a43a3f4a0adc611043e07a40ad82ed038a1afc15682af24510aa62158f24843f00bc56581e902b60bb41e941cf89c20fd46f183f282b718440b890f905a6259c0e281e9005e056c0e78b6514c9073e16981cf043e2a041558f54843f073c16982f306361cf47f1870f10fe1cfc39d87210256381c10f41cf952e0bcc169831b0e7a073c7f1870f1695056e0ad8d14839f199c39e87c91fc61cec3be8fd30bea073c603415b838a43e44b3861103d23c3473482a9109a2a6c5688a8702b618bc35f415b82560c4468c828d03420afc12c815b0422173458e42a99cd20b4c179831b0e761c8439e81490cda04ac386821f018618bc1548b371906462c37a4f0da1f2259c0e281e9224643b454c82911e1943b6891868705e60b4c18d8f0d166e1cf27a8c55f0ba1259e308896702e1381e8a38dbc92cf00bc4b38aca96cb2d9455d8e070e1d259e0e28f5103d243e416c812b12ce0aac18e873d1fc643b454049678256098c16c82f3225a451438789670e7e21fc14884e3062a1cec390821f0d12451e2e285cb1a0d087e38680c3043d45161799158a25b04ac87642a98552086a884c01b002e037287cc611160143b638685cf034206e4853421f843e346284cc62d21b13d463088f5102e141f631786a09ea300bc56581c503d218441e986bf0c5e3464095870d0342068c0dc925e87a7071430880c1224604ac38680c307a62e126f1c34708550f4e2ee8de30c0e0f4c7ab4de3953247f458149e98b761a0a308c611033a27da308c1c5060a07a4172802f1bc61a9c343816b1df227444f482d909ae02ac0aa86110df13be617282410651378e6f189f69c0f1bf43758ef89bc700bc56581c503d205ac7a88b8505b20b941208ee514461c147038fd304d625cc6f14e078e021f4c7f48e069ea307a4172824102d63d44647421f8bba087a825c64121b13e7605a820a9dcb0c146d7c6ab0651318691683188c9708f418082e50c9507160e289f6971b0bdc9394b89887a17fa5b2c0ab15752d36337825b0595295e12a8690838b06740e249fb9f761f5482541c5838a2e1a4dbc2cf1b5d071654b81c5136e3b940e289b093b30b4c18d473f85b21cfa4e5c2fd1f3a1f1a0e2c16b038a272c4ec8a5713f52c1e169924e94af295c5834b378522288c5c44b2ba43e3f4a583c2d323652b4687d8ff7180529c618d8fe521f5071654b81c502d607a45388b00953b318410f4a71805e2b2c52b82cf24820c6a39fd0fb166d07160b5802f038a2e3454e8ad1160e0b840958e630e7a1cfc7f186eb11563f4c87d8b4d01fe2d946438b2b028e01c48c1425585c229c20e2c1c504a929c63ec87df0e87288c3a1425582d600bc12a8a9b14ca29c416c925d24ea288c39e425582d600bc93a8255159507160b5802f0d7641f45c68a9d15a22c1c16d8e630e7a3f8c3e48a231fa617d407f826d0256071283ec16b0d7600bc09590991536299453882d905ee0c6c39e8fe30f92288c83e5099805e2b2c0b58a5721322e1451187d921f109565c28b011446095284cc12b02d61aec5c28b0105b2398c39e8fe30f9241f67e985f501fe09b40e2cedb038a051a81fc4e30d0910361dd8415081940de35883289cff062405a820e9bdf00e405c4deb84ae0a326ddc7c70df20b647e982650be936be17b8dab85220c626cdc50721b1364e047814683cb079437a4d3d8c561c8e272872285630ac49374d37818208bc60d43d385222c020f4c9f7033a07a210ec4d707a507a652881e9043a05c2391c5c90d01020e1858082843b00bc565821d152d09862ba853e843b07a410e8d370d4e098417c89b084c325cc0e882610e461c142ee89b11b7613a40b04d37970e07440f489b704c21c1475489b083d307a45284c67855e0a32391c1d104c243b20f4c02f159607a454b42ab85222a64131c6a3224509860548fe304c6128c8dd41e9855605ac1228c6703d1097e00680dc83d3074405482dd06221c8c13086fd0e3e07a4133825f1a6e40da130c0a905ba46ec0a784a304c134de0e886f90e4248d2391c1d11906098c391923698cf0bcc5804c1b82561c32155c02f159605ac1554b9f86123a22155ca9701520b5c0e88a57173e46ec251826305552e7e52b8fe305571cf418d8b0084c3099c13082ab03d1097e7118c1b05ae097a52bc2f305f62c1a131c2dd1fc61c74364814f047f098c0f4421d970a294410e907d043a27dc11f8b01192e1c043e98a5706161aac8da8b9f033a2a5a5cfd147136108fe4fb821d192e1be48a289b1152e2c0411f83070f522e1a10ec21d1709288e1708d9a84670bcc5cf421d82d627dc68a84d9043a288c5c182910efe3f4418e8b0083c308cc0f0421d8612319c284862f0d42067410e8b0098cf0b845c38daf1601097e37c86fd0dea1c7c12f4a5794ae345212fc2a904be07a2567c1c70cc9295e7f48b82945b18bc51649b581da27da3e6c2fd1b4d03b60b580ec8e533fe40cc40ed81da2e12152c1d51fe20834021826f8ab606620adc0b50166008481c8257024a) (ReplayFast.packedGroup 6 0x2acc58f8a2f162e0a3c083817b015e386c2fb8d848447088c91189ee8447088c1478acb091e2b02111c63506d635541118ac709122b2a111c17b245a088a03cc4d50b2e15642ad85950ae62c2c4ff8b2f1e923b4c5b48b7715aa0a3c31a895100f20da46a94ed39da62cba7a4c5950ab22cbc91a8b691da712147a444d589aa155c32d91eb0b2a2cbc7698f498c6a2df2769c48902de2e126c5c4db08a5355676983751da9354e6a983751aa92f6e2158f48924b0f3c0f38a0c89ab196c26a8925091e362a492c65b0b2a13540b79239090618d459244d589aa15642ab855b0b2a196c4928bda950f104491d8387150d3b769058d6097b748dc22c84ab01fe2ddc0b7923909962f6c55982db02a63f8c3c28edd0a1a13bc275924d966218b45924edd882248ec20e4bdb82de48e42658b7708b203fc244816b249a01e476e89091286231c238846b05b6054c31686f917b6254a926c63524953b761c783831e5a06bc76e524b9ac20dac1ba8d66a46f2c7c0b79239091218d45ad49258cb624946c5c16f247112ae25c84ab08a5249626a85970aae156c2ca865b23fe249491b8ac11b1608f44b04d8b92762914892817b0152362a492c59500e205ac91b8b1f151224ec4d1842305f203242788924a48313fc8b7523f896214727c6cf8d088e3d8a20ed23f124e1074498523f8846108458b523981da251a91bc559246b051422c522d891e2912892d123224948a6171903706511cb6277872ca43f1384229520b9dc606bc79b5051a0a20d1288ec03b0f292fe631a836a8e93111c3a444d582de13524b0c2e517f113562ca85590b2e487c26a89e313ee123c24489ef241627d226ac16f245227ac26a89e313de27dc20e848913ea05ac316843312c2257c88e8a00a453278c911c48f13ed447622984a72239487e2cb85570cb647ac4ff521d89ba43a428e520b89c2445a8feceed06ea3b8a8f5c2e70d05475626d8fc6a35f09448ad4d3d8d46097c46785c31a792d2e3588b4aa3430c3c34d518b8aea0da218bc2f7062d1e3e16782910f1d46162e19156a3070bf48bb4dab859e36aa8aac2d902a544de36c831c977f135c5df46dd80aa1b72367c1b30d9d28de0148a369a2b0bb468a4ccf83ba333a5c4c25b17112d3616280250b760acc1084a4385a644da08ac14b169903ee521811508a603ec22c514b85ba05528a3c13122254516089915492c313bc2788960a26f423c0aa411b8216046a4d7c4ef09e213ac4d7512d819247aa893c7850a19448e00a800d016d44765ed901ca20f160c29f41df83be16e287cd0f913be120c4f050f9891e12244f650ed85a637a2866c4b90956115a85cc2dd02a5320e64187dc8e5b1cb4286505d89de464a81bc2b7055a09da7f2c4ef05ee37a27f0c2e9041a46141084fd385ee317230bc0b9031e449c30b4af382922bca3e0c4cd0f8109f605a827d07e13e7616981549f070b5492e4f558abe1762129c5bb0049046e21d82528137026c08d4b1988461084589849116313c361c7829a9d53156c13b4e2d8ab20d6a5c0cfbd239126b657780ab123d269617b8c0684fb012c13e49a1934a122c24889a0934b269424189ac96bf2e04245849116bd2e065c0848316dd2bfe16991e082bb13c40ae418d831a013256fcadf092a2bfa129c253226d381e17a831a91df29b438788ee9be32f942294deda4463d126f1c041223937567f18c1886ab15741aa4dcd80c600f40484d3785ea3efa69ac66d04a24332578c163028d09f61748045009209f24c0c98115fe12445784cb9825a11e2641c7390a1931ee7e8831c9247475449e84951245301e16a8cb903f12c0e3e182d51fc12b76286903b02c126d64da8af7091e2b8a4dac49509222b724c0c48b09062bda4b9c2d105aa23aa00bc017001a045a3dccc191fca47223c7c2f70f1e45da12fc4e30d0107161478c0682b7155c7ff40ed81da05c40ad81ad038a233c6f880c083fb003c12f40ed83fa03b40e283050f711fbe2af81990c7f003c00680da8bf73f742fd84c283fb056c0d680ed038a18fc0fe82010fde091c69b81708fdf056c0d68683136918fe6f1863f02e11ba61478293160518fe0ad81ad038a0c144da863f0d3a1a6c25387ee8c7f07140ad81ad01da26d431f8c831bc608f4374815b035a00bc0d5806100ce25cc69a8c7b052626040648a649a6b34d40da8dd492e725cc6e68ded036634d26f1c15b035a07140b58d37048d320e0e28c83220e18bc0e24c8382b606b464189b49a2b172c3414c83838a18bc85b90b90fdf1fbc8d54c0782f63b0259bc3b5085527a613482671c591ba618282e70dd2155c341415785b2134c0ab47a989c6114a0e2cb87005e2b2c3d480ed038a1a1c4f441c582b62cdc3d4802f16022e144f482f7059e0c6c14784d915a21cf45b08fe30f923f4c3be8679038a03fc05285bb223e0d4c1a881991db527a65808b4705ee0b3c92747a981da301c3438b4705b21c3c37c8fbb13d20754180823d13f61ea24f4ca9705f627a2603cb37136927a675487a982d626c238fc2fb1d5103b601780ed15950c9618387a884470c944fb41eda342256c0cd8f83223d03b60768b3706260924017815b14a205ec054822281db345459b815b160229440bd80ed14a202a4173903f247e1bf438f89e903d92d9617382ff206d2d2e173903e966f))) (q (q (ReplayFast.packedGroup 6 0x343415a82c3184e154e13c826b139d064e3ac80e10aa633440c98bbd008e34342238bfd0e8e1d3481790571dde2804687828b188d1d6607085531a1a195c65b455386be19bc25a866d0976154c379c6470ca619343e58d2a8aa715a40c980470aa62ec46448d7522fa335c66a8c3d0f3240bc777822919b60a2c61f45538aa615a40c98bad080a33022a9c56901c2064c02381b50cb22ec41af83b5095a12ec2298bc9088e43045908ba1051619822a8c461181a154a0c9c0e1008e064c6688d0d1faa32dc32b855108c637fc0a28c2683271bcc02385690eb208a46268cc10cb23284145917d1bae346c0c98d248eb3011c3ac879f19821964650917d1bae346c61e8d248013118400490828de73d2437980e10cc21ecc5ae8ca48f67038433084b506be12ec23b8653095a114c8be8dd724be064c6938cd708c21eca0c9cf49007a011c0dd82b5058630f420385ab0f361e945f9814104f206640c9852b03c607fc10a85c117aa0f3c6004bf3857a0b0c14646f38ad2011c2c0828b0de608a461b8dd7042a312c2038bf28de7194c2b480470eb21bca41ccdd719111e4641c879113dd27964f289df0c1e27326bac6710cda08b46ba4bed997606d45e045259a1245f464a40fb864e1aea070c0e117da149407d8b5d897612b422984b506be186423b8c89249a32823d9c44716b903ee25a835f0976186423b855b037619c433784ad0b2614fc1b8801d002609bc07d8c8908c2223c2238ca08a4b2fb4070855b008e06ec338866f0f66164c29f801304de322412e8647194a0a2c6508c370aa2111c29247b38ab62fb40dd87b319492fb62ad81bb17da419a92fc4bb095a114c25a835f08ee346c66a924d02412fb63ad917d01c2156c0dd86710cde164c29f8013032e07fc1af84b509762014442925f08ee22742308cdb02420f3c5f6525f8cb602ac5f8524d888e19242308b5c93eb164c29f475b837612fc256917d13ea0fd2023d24d0eb60dcc0238e5f20dd495e0dd84bf095a0fbc0c283ec808f497c92b81bb008e044c137525f895a12ec22b5257a4ae49343ad8bbd0706339a92bd24d0eb60e641c08bb486fb0df45dc838519c5493e5438ec6a49b01840dd803d24970dcc048523787260dec67351ffa3fe0e1c1ba8ce2a3ff33241bd8ccc8eb70dcc0dd875b1b9a47fa89dc1bd19292a1e0dd84bf095a163c54383f28eb70e640de875b2276334291accfd0b1e32428ffc75b176244ee2b091068eb70e340de8373071e2ef4031913b220d06f62ad8260837706ec1b9904123fd06ee91a81bb037206f40d68c950056321465086550b221d6c3cd5235a46e48d28ffd1ff0372323291cc561247148ee2af8c98a4733234883c6710cde0cd488341bb837206ec5d451ff837206ec5d481b9037a32548ff923783463d5a91ac1b9191147fe0dc91ff191148b6337866d0b021912911c6531d41482e3298cd884c319c4337833504c142a602181ff21512a0619a8a80a3ff06b436e51fd879e410a8bec6710cd645f28f5c67123c719b4102517d8402478a228c39108a1347e68f87988b13150c2c4437999be0de45e8506fa0de2ec41c18cc8a0df0dd41c78bb4a0a30e04658464f998a193c6974ff38c9a19646614fd987020e346644fd58286311a7d8c57b19393d5e338866f0666158429f4f538a96111c1e4833c9e93151c2a28cd89dc7397c212867e9dbb018401e81bb01210a864a885bf126106562ad81c704020652110c2f306360a841104edb85ea13c46f44ed38cda41ba6c2c2e51fe935662d280790ae616826aac2eb22f9354e39e8d479fc61f24641c7d70be92c962aa90508a4b43042318525093618543d7876e963f0ba47ea921b0be111c623891528ceb19d47bd83871ebd19d61af837b0ce92b1e1de83f2950f07fc5f24a0188c6126a4fac1ff1fb11d261d6905e8ceb3d9c1ba8f7a8bef01cc7a384d584da38ca111d1591f4905f617b84f51f623e0a03cc4d50b2e15642ab855b0b2a196c30c822300f205f413d80ff0bee2b8431a862f164a19d459845f78cb6156c2ac859702fa17dc8ff8edd0c6a27d424287488bef0dd41c785f68e932ddc4f745f78cb616542ad859702fa09ec31a836b1ace018401d809082fb196c2ca855b0aae15642cb84d5044601e40be8aa90bee116407f86190c6a18bc5638ad70ceb13d48c987d91fc620922fbc17d158216540be8ab30c6a1214563417d8cb616542ad85570ab2165c26a822300f217dc4f18ae1051e05f458f860f1ead05f61478f57095611041478d47140219d45438edb02fa43743a690570e921864323924d092e2cbe2778c8323251d2622c80ff0e9213ac8de8fa48e93191c3a44a01851e3d4a2fbc65b0b2a156c2ac85f7165e28026a3cf3704d23b8a597c4590c6a2cbc0a28edc965f11641c7814524952806500865b0b2a15642b986351a8e09a45978f369a8f15642ad8ee323fa0e3c3d68d469403165c26a89db0ab2196c2ca855b0aae088c03c86190c6a18bc4fa8a0109ea17d47f991928bef165c2fb89ef0c6a12144fa45f789aa17dc57a8635090a2bf22fbc65b0aae156426a85950ab6165c11180790bee15cc1478b2f86ea0e3c6ac8d451e8117de2fb8af5051e3cda2fbc60f1e6a1214147863515f9088e60a825f1a2a1c8c34084df04462c045708369891e2bd2111c22313c6) (ReplayFast.packedGroup 6 0x2c403585610376163c8838cea81fb02c4208806b1eae06ec1af80fd249e163c10083fb1a2d08062b883b681fb0d7c208806b1eae15dc1db92210376011c4f140b1840202c45d48201040a32340dd806b17ca16ec16382b5040208442ec81bb00d61d540258333058612ec07e4205837601ac1cf8dcc81fb017404c909720f2048c6f180fc840301ac2088a870cfe06ec0dec75501c30ad4161915a816301c4208806b1eae0804058913b037a0edc07041bd8ae232740c9c3fb191902c60358411249e3d5c2b084b5095a19ac3368193037a15c42c980b10f6614720c9c07103250806038841100d615842c280e10327441c1db40e180d6011c0dd924f2442278a058c66d0cd61adc69483fb19e901ae05881bd00d601c4102841107724102058c2050822495c07080b1067a33aa058c0e1199202c46738205082201ac03883b324ae011c0dd83c913ba06d465840b180d60384664802b00e208142089257008e19c4337855b016233ac2a683c920861d2c3d3819303c6441467685710a7e0ec443841938ab606ec338866f2266004c14c40b1840a104492b855280d7038403581bd191a01ac07081bd176a07240f18cc90ab608142089257008e06ec1008caf19d62f7c2a683c90e8e1d2c3d386710cde44146768571110a14fa035c205082203840dd8193176a339c01e806b17be1004070840519d600f402e80b1180901ae23a803d040a104492b81bb03fe01ac20040b1840a038466483c9037619b40188b1501ce02543a586e701620ffc0f1926b19d911d60708c8c880b0384102841124ae0cf61008c8c832708142089257080a11d40c98bc104022ea20c9c193067a19c48f18d16867b0cd4102841124ae19c4337855f04023ec429f4193840a104492b819319aa080464441938aca081402385470936161c3cd9021162a1d640238565040a151c24d85870f3640844398447067a05140c9449b840a104492b86530aa6346a23ac405040a104492b8d0904023252202c205008e101423a849b19a234347a9874d0dde050c0a28c47184e32dc13585a28937126c41c8cd689370814031841124ae06ec15e84ad058612ec1e4858308a6126c74c8d25088e194c81991f91675126e65084bb095a114c10283c90822495c03184470b0640cc3298d89167511d620282050822495c02381bb178a2ec41e4806f1d3248841dc89dc880b08140dd840517520ffc5ce822b18151016102841124ae441c295840508ea0ffc10a8c0088eb011c23a856509361e6c22890c68937011c102849b0792150c20892570f4a40848828b1503c602f45f5449b93be3d4a202c4ad0976322465083c9080911d6686820519a20f242089257095a12ec202c453088e2ce2102c0e10bde0814202847519ce273c5de4475837a2ed41d68edc880b08142f780e1080a339c2bb8525037619bc338855b0a7e03846648c8d0eb63b5c6578c0517be0f3c07287f6880b08140de8cd1037a34340378583196e011c5fe84470cae1d3482b9167093508160708405040a33248f58cd6840b10142f78475040a03842908cec840b19c433689cf040a2f1223ac40501c211d467680e10a4335d46464475880a47ac65f81b5008e32fc6928bfd0cb243f2228c6530cb23302202c5ef0aca27b42288c891752101465044518bde27b42b285250a42256c81087910a4a150c0238cc1036a162c3cf90c519b2150c0238747008e00ac23a83c5036a11440288beb2152303a3c8c5ef0a4a15944f6852112b640842d581bb0f222ff465647918a8619ac0da89ff097612b4229883b0f21256e2b28543008e1e6c2c58587036a194c66045218a4a150c0238bad0a421e6c32c85868a432ec42928543008e06ec25684bb20421ebc3a38b9903fe256c12e8bc90cb2111c290845313cd27b6292854301c2011c0dd84ad0976273c6648c8d1962196461e879b20421ebc3a38bdf03fe256c6f88cef04ba111c29089e7867a16fc52249dfa042194c3cd8c3c939f06ec4e7452581c21494675917d191914960de85250ce219b410281bb13be45f466a8d170aca273c5e0802b13ce33540238d1b21ba401491149e7a2fa06ec4e78bec93bf48ec88349cf874637322f7d2570bde277c67e45ef93ce33340708ce3037a33e42a380471a02194c2f78cff139e30f22f7c0e119c619c4336857b0bde08b464849cf8f3640843a389ce93cf038467181bd19f2495c02381bb13da2f8c4f78cfd1a0233342a3874720421e6c3298cb3187a33fc4f381b51922375c5dc49ef8ce219ac7aa49eda4ae02f24f3cd01199a12b433584bb08a6111c4f389c70b7e27c24efc2011921273e5f181ff192117661fe8bfa840319c4335855f0402176241ec83d13ea27f23d9c3270d711d660dd8d1b030a2faa3a3c03123f9154e338866b1ea10a662bb853e832706ec1e483cb185606145eb40e18e8e15a40c980e106be011c0dd84ad0cd612ec2298f490eb2482c66c858d0f321e74817907b045230fc2a9844b184205041da89e504ba0a64656455399b212ec2568453008e06ec15a82c313be0ed40a08c210aa632b23acc74703261b742b480470eb2111c2248cc1179230b432c81411d42347c6264759897612b42298193037627ba3a3c19301c20d7c02381bb096a12b425d8cd108a6343422389df076a1d1c0a08479188e118c4f64747996e)) (q (ReplayFast.packedGroup 6 0x1f967e891e08fc70b8c8c447b384a20c2c5ca47af8d7a03b23a3c3330672138c22a47179ece0f3c6d145a9881a40a437c453d8fc639943f5451588362012288c28f063906de210850c80eb186482e404f900a01d40278731075a060c03a8731084a146c00c81b70a22400c60845118cd614420dbc66b002642742884075866e060c26f833300ea0fbc00e80130a2a173c05b40758a6e060c335804f0a620cd419980750d5e16742cf83b103961d1c00c8013213a021203ac07510ea060c2a9804f09be1474298833506660ec403885850a6e05bc047859f0c8e355429e81b710d20a3c42d41b78a0606dc38b8fbb116a20143e688288a7b14ec298853d1079154e26f85010d4a1472226c23d2021060e03a844d1161013e19983350e620ebc28b851b076a109403a853b0a62006400e8def0f5e19ac28881490566302404290230baa013c0c181e3011e1f9440891fb02920ccc055855317fe16a45fa47af86660cd439883af084a0ed400e8def0a1e222c40580ab0a362fbc5f885108e6301d443a45538196206a23fc8850b7e211a202c4ff08f101d623f837b0aa601d43fb833306e6101441c8f1088ff0dcc3ff855306660cd46638cc908fe154c20283730a6e14c439887f68aa70dcc29b8531066a0dd41c6838700ea1ebc3d9407580ea154a41cc5370a62417a3ffc40506e600640098091080a0cd419987ff1ebe0e340e18f808fff0ccc1ba838103863daa3fbc33506661fdc7ad83931eb11fde1c0837b1ec11ea627f851c88ff11fc215479187060e641c78f5a8d1b0dd41c08d5e806f00dc592451986660ce43d444758a0a11d2202c373080a10ac199833520de101428c837507062ebc2884675871a359228cc40506660cd483785191766144228cc40506660cd483791f30a230cdc19c85108a2b13748e3450f889a01d42c7447f866e0ce42878515098501d623f8335066619d428c80750a360dd4679467588fe0cd419991ff0a360dd467a4519866a0cdc19983390e8e19d4288c5170a22130a23fc335066e0ccc19c847f082219d428c851323fe01d4261458f86660cd42c787910d1a11343d78387080a0e4c7ad81cb1e1d1ebe202833506663d641c68f7303963c5a346c44d080a0ccc1bd837507023d840e58f10880b101419a83330f5d0e461c8868c8f2311343c880130032492a3d9c5a11ee51e462c7844d066a0ccc3c887af8f5e356c1bd8d5c8f5f0e1c1ba8d628f23163c2268405871e10122b1c56310491d6e17282411dc91d663d988aa8d9305d40bb86c88b1f11342a9c373085511162228734889b163c24d88950aa611343c84475866a0ce4901444d88ea136418f875b0eb2163c19987851fc61f2422688250efa481c07f80a50b76447c44a475b8b1e1d6c3c28fe30f921df41e792068eb711d426c831e8eb311d426c875b0eb2143427487ae8eb7163c1998785089a1d6a3d7c3350672143427584ef10fa480c446458f88ea11fc26c83330f5e163c3c2831f0f211ece05590808f5f225423a84d90f5e13b428687851fc61f24412844b0be91ebe23a847f0f211d6e2c7887a8eb314342748887066a0ce4286848b09e221f465c881a88ff1d6428d851708fd1d661998f67199a332c3a3447588ea21d232ac2f706311546047859e88eb104432a875b0aa213743ac8ad108ea22423adc75b11091e4629d85370a6214f4818475b882a20123acc7ff005e21623a3c5130a323f7232ac6550bb211d4397c89d0ddf120c44a46e7911e122c44b465588220ccc19a83b10bb215442538143239d17be1708fe30f92465c3be45d98836104c3fb458f9fc63394412458b8a0e32e22b1cff7240d11367f187c9104a11342fa455386660ce46c54551866e0ccc8e383ef0b76149605285da8937111c22491de88ff0ccc66e8cdf0a223f7223ac3330672487a202c33506660e541c18f5888030eb42d243b3962a0e24873436d8b5e16cc11c433d8aee438214ec053005221e20ddc23d1b0903860d88f02816319541b6406b9e3e06c478240478096001c90c91d8800f01ac0588007008e11040704047800e02c40358f57008e15dc67c4047800e02c414e806b1eae06ec023857d19fe0cf461e9234867b02c4003804700d63d5c0dd875504ba0a746808545056a0b0c13c85850ac61e6c3d786150bf2340c2bf8ce32182310c6488141076e493a14ec0b1000e01ac7ab8cb30ca21964681857319f103f63188476800f01ac7ab80fd1cbe3b8c1d380070cd619b42c086610d6e344a003c06b01fa397c1cd83a707523d5c25a84bb000e2f245d68bb50caa16043308477179a11845bd4007808e01ac7ab80fd1dc6397c1d381bb067a06d432c85630eaa0974335866d13fa199435d8313053a1cbc83d90c50f3a001c6b990e50eb10cf6335866d0b02198435b8cc4837b08a461d40fd837606f403540e18cfe2a1c64840b180d63d5c2c080fd01c201ac05885850cc23d5c02384b509763fcc2c18477164e0d1c5a184151289064e1708bd281fb117c0c980fd00d608161cf8c68832703f40c9846308c2050c627419399e211940a18c4081c301ac2b084110cfe2a1c33883330cde423464e806b0ac203f423f84110cfe2a1c0c940b181fa02c403581bb01c20eac684858f1929038603581bb0eaa038472f42018ca2154207ec20101fa48e4035420181fa) (q (ReplayFast.packedGroup 6 0x6bc07d8cb28533001c16182b504ee19ac33685d301f634047868ccc84eb0a7413a853d095a12ec14c855908a6328424d8ba91912111c1c78aae8ba712ec25684530cd633042e989e48533002433786710531174e656838f175914f600486710cde0ad41618ea90531126e0038c8518ae09a46504275853a051413a80390f2909d600382b50ce20b1c25f84ad0cd612ec10585d3093614f43b882748c8b001c3228c5b18f209ac60b4275800e0b0c15a8275097612b422a8a45108e2854322d07104d209b460f45d38aae174a29ec3f50ab200fc22b835a8937001c62b8bdd03ce32621bccb35156e2b44591429d992a00ec29e800718da2ef40148cb7035e0de4623849b0c8a0a7224dcbbd09360e5467c4379800e31b45de8029196e06bc0b982b505860de476f91071a1e1504328864f071e33442ae8d7504ee34343308d091a1609a48b085f910ba15ac2d586ca8c9f343c65b8651000e31b415a82c304ee3434330826915690de60038c6d177a00a465b81af19ce01541bc80810c8b1b7c83491611a190de6335866d01f60de229ec00718da32dc01d82b50586126c67c8145028609d461382672082311c25a84bb246e339c23c84631561126e335866d01f7146c07d448180aa0e0c861437f8faa496a1bec0610f5608ac3db437986fa33e45de837f19cd0d1654985e716fd06fe337866d034b15cc322403b80762f440d28d13000e31fc6628029035e02c469641a5834a33d48838cc5000e31fc01d8bd1035e00a42ac8d2d19be4584389906b17f9069600486710cde06fc68985770a7e06940e08ca8837f0d7c0038c7f00762f4433784b5057a19b416184bb037e0a3436786470f9506fe0038c7f00762f44145864f0d9d0696662800718fe00ec5e881af056a0b0c2ac8ea91a5a0de413489cc807732a429e8481198a001c63f82b50cd60b0c8b58061037e1bdc5f8912b004600ec66f8c2f04ea15540d282670e26275c46880ab20d6126c1a2453d890233140038c7f058e12fc15a84ad058606b429e8e05185e09d4133916b00c20fdc5f8912b1a46084c1fa892519bd163629586448903331400387110e2e381468984811a5e159c2c6448180123414338866f22d6375c2c0853f17e21204694855d0aca312466f458d800e31fc2a486590b1a1e6c8348ea3028a30ba38bc71122d60fdc24047119a0a1c441c38cde8e23341438b81cb007e0dec3888cf48e2f0e4c689453d800e31fc6628e05035e44745e844819a4634140038c7f058e12fc15a84ad07e62fc410983cd03ce28aa18fc41b063d11d617a82d3099a0ce68ac8154866f398c7de871e866b0024108820d01324132199c30524e1060e03c85a0809f00242af8b1c803300241a080848013013c454818308ea002419a8339003220b424584911046207c2828479103604fc3a34019809e22a40c1847509020cdc2788019099a0ccc07f8fa51fc61e14286841110f5120624081828a33496c7db8e648a1f0a5418e418383061cec00c853b0a79060e02788a90032143c19a853d0faa417430c8fbb03063e8c08c847d0a32119445141838e2e002400c804f115214f43ea8fbb110a060a38bc04f1152002428788310a33146439746e7859e46322c7c4030e6914f64078019001220cc17a804f1152221437340098b1e143c45880190a7a142c004850f0e2e0bdc169874701fe088a38bc519116d1b9e00c865585a613342ecc41b1bd114f60b688a90fee1cba29dc2f713b114561288cb481c71af434340099152002407180c10ffe11d427186be83070cd48c9861908fa04647d18828803f151c1d9401d85a6195200cc00910d1004e17f91428013002400f8019002600740b5853d1ba60bfc77c85150d4e060a28ac16f1152221426685150a75154618285508a7b00240718019003a210c6df453b8a1a1e0c7dd87d50012038c00c801d01b636fc29e853b10aa3994419453b8f9a496c409453789de06da298c6b1182911fe19381cc86670ccc22c43378dce1244241889e80130024208816f115205ac29b41ef899a1432090c9fb203902fe182869a801307bc3988333066a0ebc29d85310baa17641b9833506660ec40e48073066e191c05f847f10fa3dd47b1865b0aaa3e340048120817f176419b8333066a0ec40e480730a7614c42ea86b100260ccc00e8f91017e1c5c4028da290fb14ec29885d508fe3e422ecc16f0bb222a23b4c2fb0bce03343b44847800e317c2238c78908705ac06d480583ce210a2c7c04f115111fe23f88b08a6f2014414884701961f02071c53b0a6e17b402780e30b1e22c2071c0e310fa013c0b8842909ca1ffa071c50f1162013c454888701c61a9c343884723822012443c04f085221f2442c4ef09e220ca43ec04f1152038c23a887b866e1cc22a8c2e70d4e0ca219bc335066615420f7c53b0a620cdc19981ef07de0fc427285d28aa30ec429b8531066a0ccc2a883ae90f30bd44ec487385c60ca2377c4cd10e511d623a850f113a22c428c86ee90eb0b3c2648eda90e70b4c76d4385870a3572438c2f30635120628283350672120242dc4130a19120609884808fff05243ff4859862246d241ec0cd0f8120e63828fe3238520d6185862f18ce323a40dc50f10612046003883490170c2464947ff8cda3f7a3fbc3350672162a393c1d101a61c9a3f5c2910639) (ReplayFast.packedGroup 6 0x20f620d883c81f7001c07d48358d5620d2346c3830d190e461c4839092b70e1c7a949458262412a1c5c007071524960038c5891a7001c83647a989b61ea2468c4e31f8d22de1728d30916b136c88b48b185d646ba200c1cb080122a62729248867b0ae419e48a3800e44d2203c6a90a7d0f761ee8406913f171c674489d800e315a44bc66d1f5d0cf6163833c912b0b9c447489184b217fa447c6a70d092236351903e91170c1435591b4910f1a946e043d38cd60f4a442c0ab0bb521f618782ca8ddf0b4c17a84f10dde0c6c0738fbe90f70b4c7f2422385a6041c1114869815620a242ec2d30445215617b8654908f0b4c2ec48438f0e0c7a056c4f1015920ce16c870e9063140434f482d85ea2c1a414c6cb01923f9a411c4cb0d3914a630686030a51207e6a9831a90370b4c7b7481393e621e2407cd19045e1c32402c73d1f051f9616a82910fca1dfa3ffc4cb03f11fde07f91d48fe713bc34847cb8e821ce418f47c58e764722309c61300391ede3288ec08f57109428e479b85ea0b3c63047998a0a4262395c2670e563a8a30bc65b0b3d15be69b831c88a30a740b342c38aea4402150c417124d0a6e15088e684e30a6c17182c104e209e214dc2c30e6d08e613a8238852f173c35b427183aa0b0c171830104e245245a682ca84e30b0c18091e503aa0b8c194804105361e647da8191030e09c4165829700de185c855837320a6191c32d813f1916328c64f8c350ade17e42284617860207543cc8fb505c60b0c13882cb052e01bc03083290c2e146c90b8b368c2f07543cc8fb505c60c04161827105960a5c257861709820fb4030819100820edc089835a8c2f0c040ea87991f6a0b8c16182710596053430b4799858616ec01287368f171a346ad4747836a3b02161c2e3058609de00382768e63005400680b88e5f326c7638b768e2f0bcc3dc471385ea3dbc89645a98b521c3a388ce0b08c6389a379c2f505a63eca0eec1dd23091b7e3e686dda0760c7a369c63d0c6e06ca365c4f122591a7616a90da809f07547f8804f0415193e16986d3003919167f18b2a8c673f8c7ed88248c57023404480208ba71a1425382990d3916c62538baa8b13019c7c740098132010400445498b8a06ca29fc62f174514f62d7857b03651486317866289770b5470344ad904a234c3be44518f1611a480444078b6202741e1400980123ada1fbc0091a790ece004907e8247002409142278012089a1bec00922410d060048ed2867b002480042bd801231ba14ec0091a0d0a6e00487f285330024315429780120d0213ac009163908a60048632826b002409a41bd801240e20dcc009212906ce004853e8043002401041818d6e03b2080c0630f8903ee0dc91d881b300fc1ab403b81b2114400480fb0076060406c85850ce219bc08086610b020a2c5fc853f037a15742b48275036630ec65f8cbb0452438c61e42758cda3fe20dec007196206c463141b3800e06c40da8c7518ae2e941be840717ed04060c08b2c81f74104004818101b216140038671097e19bc25a84ad09760a6407d90910ad204040d981bd0b0214fc2a0864521621e64817822923ce30cc0a08ba4837b12ec25f8007096a12b48488101037906ce07d84bb097e001c25a84ad2122040406c8299030216140d98619037b11dc3308b26836703ec25d84bf000e12d425690910202060433782b50cda0b0c63e87cb04ee18d45584101800e11842318c7d051630ca07dc0d90a920a640c080fb020219142b490b10f321e7c81790c5045206cc09f8c3a836709a451b8c4d02822f2207dc00705860ad413b8181156500ee0c080d90076410407d8549053206cc6568cc9036215a4858879b0f321e7c834902f218a3a8c1148a37184230fc0a08bb083670a642a48275196215a40de81b3175a161c2b4879b0f32408481787450452307c0a08c3a837b15a42a486dd21620a5c5d68799183e050481781bc853319bc25a866d09761bca13ac1b1053609d45e486dd19dd09d60d8912f0536051461640fb800e12fc25a84ad0976316c62f90910cb215a407d807305322e9413a8c56853306d436e42758a8e001c8b583b317b103ee003866b0cda03ec62b418181b209d406c829908a2001c1cc8381072641046318bb519c606c43128ceb0a4233b42b285890f3641a40c08bdf22d6323214cd04120a109d68208fd8820333bc1348cb081b30a7401d827501b2072c2d2865b000e0b0c15a827703960b1c25f82bd095a19ac25d857722d60fdc2d08213051a15640a0845307ea19140808cd517d20a642238d1a8533283c0578ab882032b5450a85bf1579036614e8275000e0ad425682c3097603645d68ba5038209dc5e482690aee16842ac84531762111c56040d9853a09d401d81c11ab20a6406c83950b4a191c82084bb096a11dc00382c3056a09dc08081af139a27841348d2b08c233ba080c4bb096a11dc0808cc3196201548414101800e0b0c15a827708820404660844b088e307c65680491c59040633581af13ca43e4695848119dd036600382c3056a09dc2d28647097e12d4256866b097631e463e839501b211dc848805508c2420c558860f165103662088007097e12b425d810101b2114c62f884707da31c41e48b128533001c335866d053203ec0394299867a0a6224dc5770b410a6614c866b0cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c45745378a6e229c27884cd065e0cc42528701054e03fc34091550226217a29bc2a70a6e0b4c16c82e110d61f8c42f453788b20cbc19888a7099a13c439987d1054e14dc2dd92070fc222241a387bd10ee10cc24488a08fc3229c26684f115721e1442d4537914e1334278832f066212943808155014a433455c87850a1a104439987d1054e422429b920710b6222229bc8a7099a13c41978331094a1c040aa80a515721e1428682a7079a222429b88610fc20be4424844d1082325c3fa47e1914e13342788ab90f0a14345ae87f48a6f0cbc19888a7099a13c425286d91c0d0a9e29b88b30fc2251415347ed9646051a204c53711650a9e3f08159081205c43f6888b054e1fe23f6c537054e20323f0c8a70fc20a9c5d247e18fda1f8445647ed82b22d2c20481708fc3226c24588a6854f229c266841b054d14de45384cd06620cbc27791cd0fb21c143c2850d0eb2207441784e310121fb445384cd06620cbc5d98701239a1e14410816b227220ac40a849522aa205c07f9171103214dc3f0482190121fb4410816b105520863f688a7091605ac410482f8fda2e840b5881d1012229c27784cd06620cbc8e687850a1a19a439987d117661c04415882f092a0b84340877d232e205c07f8c8710312e8645384ef099a0cc419791cd0f0a143438287d90eb1207640487ed114e13bc2668331065e47343c2850d0e0a1f640b58759103920263f68bb502d62ef44048331065e229c8e687d90c322f0c31a8ba0977b1fb4358865e9773186432f4bb590120cbc19888a7099a13bc33487330fa22ecc3808893115e0b8464148098fda229c27784cd06620cbc8e687850a1a104433487330fa22ecc3808b4b176a054c0aa80ff014a202433c91970b7643345dc908902d620625dcc32f0662229c26684ef0cd22ed48e687850a1a0bf45ae880290132ee441782fd10112ee60b587ec9013229c26684ef06620cbc8e687850a1a19a45ae8808976b1fb45a582cd05b20b848d7885e8fdb229c2668331065e47343c28bb5063e1fb25dac8a706620cbc8e6873d0a75201e17191ae8ff3229c3fc8491100d2ece45384cd06620cbc33484ef09492ec6819871500d21c323f8c48311251a86318862703651a06198832f0fe1114627186850d020abc2e485c3053a11442a782268c730c2c31c86a0975f172c3444799825a1e625d6d0af07e52eae324867682d31afc07641358a0e04d40b4483b90761cea5d4c6950d09207640e849110552e963fd84830ff12e8641084831039229e20488a6973b0c44744483b864a067412447778d7603b2153c331065a0cbc41d80cb09f60a9c3bb4759a34e0ffc65e440988122e82195c32b065e1d62431c3bd03651fc641284d91ded102620488630fe21024431816d10fe205a3fbcfe30fee2092431c16d104e218c4014b8189fe436259ac1bd00420d4c22a4b2b88ca2f0a431c41910c521b6357868690cf0d6445a486385ea20ea428c57f04fd20ee065883a908b3fa41488c7a90630d3c8e547e9827619046cd47e784a2467a3b3c251187110260b68409104d1c1e1a39015095616ec2928e7c8dab19e42dd901488132cd436a84090ece1f9c20884250e0e370c43084fb019620ec1538baa8fcf2cd436a84090aa621b23b3c7ed1b862032204cb35065a0cbc38385530d4a1044212884501961fd427d8b2b0fd220c444385dd05da10243f38dd50ecd211617a883b865a0cbc27d904902c11c1e45986d590062cd436a86af0d660bf443388ad0a32369c4288fbb0e760674287883a8dab2ea427e832d065e1b542088425174a1fd236ac8030daa13f417e86691b4e1c142698ab88dab2cd436a86871006137c28e84ff096612c417e816f0e0e21144318b811b4d1c1e1a390351cfa051489191c48dab200c27e82fd065a0cbc0658da70e0e1b545ce840a97532ea44014bab86620cbc26b87350df245044334ba9819613f43348cbd0e0a135c55c4ba58196102c3b5870b19792e8e8b483d096870b548f04b35966a2d0c5d047ab89ba1eaa436c16f10d92e860b78866973b220c20a88029733190423e4b3589f62cd25cac1611f761cec43c4b5d86620cbc252870b0e020584073815496871364198832f0cce13ec25286d909751dde77f8776966f1404354851c966b05bc404886b05a6334a595c4fb01a60cb4197841108161dac3858e649653141c8b74b2785c6424a592c0cd019625d2591c57f02012c861be81688ed3104c49a44a1955e12843b44b1d8a6e2c4e80f883295730cbc1988718956f170c0d9435587c20d5255ac2f705aa132c18c86510cae428482e4ab18a1a13bc27889c10922269a557c2fb0836179c62e4a8785e637a229bc4c90a6d223e17384e5111d295e23284611d0d28de73486ba8e933a1c2308e8e880315cc3a48079080128ae2b9865b0b391c9e2f38726942b118478e4103889600cc0814a0f859e3f92500c4ff206527d61478bc68f9f02bc8cd8c188b7f0b7c3c485bf0f9d27ce06584fb0add27c617984cd0f960c6a4f7ce6306ff0dfc39d49ed89960c7a4f3c2e91a692796850918290630c3c41842878e1e2d62140c28705020b2a4f1c2572359234e03788d28f631e9c3d8410381ea040a4f0c62904b20a324efc0790cc9277617b84ef14ad275e0358072939f041c32749458a0a25124e6cdc52391) (ReplayFast.packedGroup 6 0x24c24fdc2cf150d26be7cf850c90fb19b40ea887c9143228484381f8935313c456e499788fa265668c8fab0e19096e12d91ac92ff2c946ef460f831606ca304c60915562c3c3078af68c1318245568605154d25c62108ae88e671ccc47b496792e212444b349718a3223ca497c933092224ba4b3c51911f1255e820914692171aec32f48b3922a247460188fe915f255c2488940915b12a489e48a7923e25644ab87c3128122864858c031279226e4aa860f1215226646284911191224e15f8c76911317342e381b29093212401043718c8618ec1b8488383aa08ec1054877951221ae2488a9e8723001c9304385a3720e441c28f5890d3164c2ca81b290c30c34590485f887211ea425c351243d21260dc909a8f63141c06a87b106f917fe21c85fe8f6310ec7c9412f825e1ec240dc25707a5205621984e122f51ec609380208a2b01a401041059286142c06280a70d0e1ec438e8105047a36e2138c2d90e7d0416063850b018a250c05386870f6210a442440c782d61c72062c0a70e3a1acc5b980c5014e1c744a186a7099a0c9c0b58a4d16fe26ac8dd86f9064a1c9454940c5814e1c7435386b312860c8419380c503aa09c40b580c7158a26a45bc89fb0df220cc7348b3e818f09c435386b31cd213344d787b10a1a1e0c3c28fe3018e0c944bf8b1d1329031e5a288331591031638e8321014e1ac435386b3128605ac5b989af0a2a13344d58815099a1e0c3c28fbb1fc6206c36580c7018a212c54a8a6312ba455407a811d020a002a40ac8150a19145628a85cf16e649ec5bd849116b514565b989af0f6213344d5850d16821e0c3c28fbb1fc61b2c4198a950a2a298a424c9431092037c701481b8d9632f454a47b18f622dca40ac41b16e51c764a18afd0e3a26ac17a881b1029210612f865f0b8608a241ac425068e0ec2413c2ed207d1c760b6871c8b5303342d44821913e06ca3f1c29923411c763f18b72847f1c7416782f303a208fc4b347e392862bf43f180a7099a250c18f87851fc645047348b40902f0b447eb400ba17e002a39cc2f7099a3eb22a4c30704a20a2414644f98b96152200eca2300390d1616c8154836f1b2c7dd878309e213240db40a7814e2df20e9cfe30f0a0c7a053c0a702de074a15ec65f1ab21992153c731212d09962dd922a842f0d4c22c41d3814e250c0b68afd05aa26ac17a8816814f029c1898344814f250c1a282bd014e48c44d440a7857a0d1439c894310422de417b889905aa085c333802f1f062b1439d873d09f21f547f187c90d22178c2ef84d91f5a1df441285f5014e099415381d30de920864a1802f158a21143bd8b748eff0ba48c442bd82e21dfc57e91e909961ce44a182bd149a3eb417b8b7e857b0b54265894308363f9418f87850f1a0af436c8ac914460c723f1d1c114991dfe39c877b0d7e030409582370e191dee0ce8a2c8e731ce45b947418ef2441239cc3450e720bcc549473992860b5418d87390e810d161a28afd16e61dec4a188210836250c0b5877f09e226aa3bfc4cb0a1a1e145bd91bf1fc61f243bf8825142203fc3f1482192860b9411e87e19fea1f823bdcb73128620840b5841b0996209c4d7850d0f0a3f8c64b8a4c8d9b1b343bd482789961aac4d580cb02ba046485b822d1069208645b816b0d5626ac3258b7e8ff7209c42d47398e7227b2381c4cb0a1a406c3c446dd8d963eec3c189ec8a43108c8df434590422bf40b58345128614840178a91158a26a45ba8fe90e063992290c94309962a4c4d583f58dba1b2a1a2c16b12860fd45bf89ab05fa2dcc2658345083631721fac9430d5603b4420875b01be106c42487fb014a380c2158521160a42dc2c98c23094e12cc88183f49093032c4b84841935613c45498a4d107244b2417c12b0f6520ae87588aa904f1e147f188aa8db713c436d86ca9043250c5b98afd15262d04210816b10d226aa3fcc41501961fe240ec4d115352066337908a902f0c6c39d8fbb102b369c4d5480d8b821de63d3877890130a74467452985d23f3a153c2a70a5112b615384ac80170a9c0054779854e1de23bdc2a70ef51b0e15386c28d9b0a9c366480389f6032c2d4467b89a2183c33d47ff89ba109459b47fb9f521df23fccfe719791fd61d7857f1b651fc63c2878d144644da3f0c78513d91ec62108b408ddf106c2504615a20a1ec430a44758dde11d2392c2fd0e3e03240e887248f9f16ec3e747d789de104c1dd8e6501a6179c7e6476585ee0b448d947338826179c7e9453785c23f9225dc73d09750c6639d87c70632102632b87fe866308f4138432f855a32d2196c7050fb22f0c4ae86190657046400942a7914e0cac245832f054e030c19687fa854f102460d82a6865f200c20482a7173a030c196c8a7065a0cbc198432b865622b2252c57f17610cae20482a706560c44453832d065e3a2406188030663106c3b2432b8656229c3f8889a86570cac4578263054d0cae45384cd06620cbc33382e1094a14dc441832b09d61cd4340c6f90f061f1c3be91970a190cae19587fa8a6f229c27682e10cce229c2668331065e1cd434086f90f061f1c07f877d0a1a19e405284110b76265a252c799054f0a9c413432b914e1334210832a854f229c27884cd06620cbc29b82a70cce0b8425287330e021f442fa87d7112514de29b8667054f)) (q (ReplayFast.packedGroup 6 0x25c40b8840b06d10d0628285c50b960d0436986f08f0f12a4655413d827a04dc424471b822649da222c89912ce22ba207c1d903650de622286ba842713e460a40238a1605c4109830d003a3a240ea82e9025a046c2838861031e008c05a822b0415084e1bc8023081e1c6c285801d02e204b428391e90f0e11e421c86431112190c2f9889f173e019c109478786f2142c00e8023102a103c38d85f3113e1e0449191e902e215fc1b282130c762222109c11b05d2084c0b281fd214e06e40c88ee10365084e7448849016a084a3c0ca3713be1a8238dc50b003a20540b8812d003a046c174850b217a11f421c864f0be6227c4918363245e22240d981910692429c428922a8c9f39a448545e9919e193c35f427f84fe05c2011c0230a16007420581708137104c49b407d8afe15cc1db40238bd2142c1bc84290e3628442858171003a04b408d850710c2043c011815906f2117c3c08e551d5a248c07a8373011a35ac029809b00f91e0600e850b02e204b408d850710c2043c1868e8905d247a40ea8ee10d7e1af4399808d028d1cce09684a1132e12a431e84f924891c6e2f48379099a24bc2078733115d0c0e0b8812d0236141c8f486bf0d7a0c0c5ce864f0c6e18f427c852983fa427c0fe82e9248a12a423c8365214e06e41c885288c9f04b468c88ad08fa15ec88192448c0b0adc81b82790cfe1c6a2f4c50b003a05c4096811b0a0e17a40ea830d10c23a240878af10456387a2f4c50b003a05741bc84cd12621ccc4a944e7915a05520aec7fd02e247a433688590c5a2e742738d1902ba089c2f487b1021e47da071c69501c5162e219847700da43621bcc50b06f205c2222c7fd24f6234427184f9154e18c4330437986f20074205c4330226326c09690bd0fda2ca21bcc50b02e2106c266831f0f0e1bac1bc80f100390de620582d3099a0c7c3c686d910e21e147f191410a16103c35e8a830d0e21ac1bc440f8ece0072205c7e700390de65468a8f156a2a2a13fcb9d02bb07f4884862d1a320c44336814905d204b4555847d245e15ec06e81b9163e440c04c88930a5103c6186811b025a3a241be80c3021e03c40a34155954e198209cc605180d038e44f86d2803b007448c850b02e209fc09c8433003a038c271926902aa1e147f18fa501fe472c096858b073e051a0aac4ed099a216c49840e381c604e4219801d099a09fc0aa83790f061e148148fe31f4a2e7c07f80c324ee162c1af840b02ba24d2205c4ed0776104c205437989da216c4a8815d859e49a449982910c0e355c17b87e9126d05564c58139803a474c28581710272216400e80e3099a24ec87d81070df21f544a9864f24b60a3c09dc8f7033a235a09cc01d1592038e484801d84fe0074071813b0272133418f87851fc620cc8aa80ff24ee262436f894515dd04e613f813b0866038c00e84cd05b20c7c3c28fe30f9220cc8aa815501fe49dc09c8ae71fd22bb427184568277038c00e813b09da106c266831f0f061e148148fe321f624f443d80cb15f60574282811906f104ee071801d0276133418f87851fc61f2487d8ae515ee3fa47348af88277007407184ed0836142c266831f0f061e148148fe315ca2304734897a81c700745544075899a13b438780ab07762efc15184450f01007620d850b02e2103c13f84cd063e1e0c3c2878d0faa3f8c36c91411f4a03fc00e843324ee038c09d87eb00ea2d5a09dc7e90039038e283813b0fd2240486c401d899a0c7c3c28fe322821e3436c840f0a1626d487d8a6b003a038c59e89b7167500767f190fb0f92133400e88571fd22dc200ecfe321f62db400e8b6e94d7133418f812d0f0640a42768507173a030c1bc49b5881e2b4c2488ac086f319041bc808290af13bc42b89b6881f106c207407580ea42f2207c50b02e209fc26689b509da0c7c3c19029081d26d6266831f0f0640a4276850b118225ee31a890a881f18d41848b9f027604e488980c303e222b421c835f06c647e4556840f09f206cc15f85dd0b71240630c905d157d23065ce80c3025a18b468c837988fa17741af840e84ff09fc15083789143105c48043798a163bd413f897b06f2230424a88c886f309fc4bd850b06f20bb4491843309c612845ce86bd0d090de626684ed0a1a1e141bc88a092f7142c4bd8170931710cc09c497b825a4104889493d931643ec4bd48d18866138c17688d11b7a39a4779427f8a1609fc0b8487b8dbe262a428c0b510911a2656d90fb16e109fe13f8379886612845cf427f92ae26d4285895706f209fc35e86870d1224f418684a11d111a2617684a90d0912860968507217a214423c427f92ae0de45ce82ed025a141c4cb86370c7a09fc27c847909521a221bcc41b0a1613342508ac5099a21ec1bc44a18d7e39b21b4c36914fe128453548598d462162582cf251bca03a46a84ae781562baa572c83322aa041c573493d899a2c6449e887b14fd226e843889a927b108c56246db88421b6a459cae51281226e44d893c91433f8c3e488b3114224fc87d890c95cb243c568895895bb2424564c93b15a22542562c9b5092a123c5618a0f16dd084e15682b90422084c0c482469573052c9294a378c5a28da556c2ed175d29fe5728a7f24a22c6a555c62d132d2a9e1768593152313e43444849909202cc0104a639cbe461c1094a118826) (ReplayFast.packedGroup 6 0x102c06f808d01122124093814513c5005e0cf801d010e011415382e51cda17cc44f8c0b0262051c23e9269221a0a0c00b91f106e1067e00e841b0a1610ac022816b01be08e2043c045054e067c00e808702d6037c172824106520c14047816b0d0e07cc58280a507ca10444b0818724d21152043c01d05ca090402282a702d6037c19482b705722134043833288ab1334318433381be142c2158b04810f050c0a28087235a2122153c01d008a05ac06f82a6852f09fc2cf41d983b2453a0aec2ff1031013609f8143009a04ba033c26909a90116285801d033e011422a852902d608f40ea82e50bd2019c84b844d02ba0a5c07183328bd3142c00e819f008a115411b8529881e36fc11e82e5034e30e412c825710a2013a22ac01d008a0cc40b5823d05ca11540d380da88ab011400e81a71b7e0b9411e845503aa0c0440c804f033a06a40cf850b0a5217b435b8ff90b8a083402188108a53106c2858429008a00746df82e5047a11540ea83011032013c0ce819f0a52082486b89d71e8627f2294c19f0836251400e8045047a1154172887d04ae0cc40ea819d0a1610a46df83011032013c098820d054a010c3aa81171e86051c1058b6688ab0094900808b8b76483a022c08b008a067c2858429081e0c86605830382622e62045c529011509fe1b1857308f9084625390e883f7141404141b988720f9a045c01d083605ac13f897e808b00743ed8045011e0c0a022c01d064209040cf850b008a18dc2074045811600740cf850b0642251435b842909c609041728ba70262011484e81a1028e04340dc88190346138c548413d8c76190c54840458866011402084548117183c09e81310116084209ec60f003a0c84120819f0a1607ec31b86b70be6173c73f889f027a17a431d86430366166430246378a0a020c32086370c9f04f42f446379cfe15f4881463195621e147f1877d068a1a243778a6883f707ec285842a857f0afc0ec828d0c7606ca2e8c4390ba1183e0fd850b085117a62f4828c8c0b062c23f45e984ae06844244211810e17a20fdc1fb011e00741208ba7014a133418f87851fc6054407f8131028d07ee00e8241033e142c0fd82110c0a00e40438143109210ec82084790a0a103a302c2e52082022c0438143028a212421d91ad08f20afc25384b314c60fba207ce690d6d08465d380a5016a02cc266812f063e051c3c280ff247907ee00e8241033e0b94285904103f6084401c909d064209041728def03ae02740a1881908fa190432186b70be613e485185b90c1d0846285814308fa190431d86430d6e13e410782110316103a0fdd0410076007412082e5174e04c41b6847d0b7607ec01282888bd305144f188488ba318ec448436d84820b940988147008241d4851801b030e045a0cfc01d05ca067c698836c819b032c06689788b4f14b40cc436d833e00741728c8f003a09044d942a78a1610a420d8239964a380a105c20b088e11240a28e5284173d940a2844b1c7d060e3188182833f007444582e512ae0db40ea8331047a0c0420580f9033e082c31f823924de425c7fc806900ca066423e91ef041908e611e81d505ca45d4226420b81f20b942cd85a7046e227c3508660833f03e411e833103aa0b940ce82a7089a1fbc10540f9860208f419881d511160b946df857d061a3fec7fc85ed0472013c338820d016a02cc0cc812f033e023c0a380f910910c366df857d060208f40ea86b111160b9418687311ff63fe411c920f041a010c0ce88108a53102c06f44e7a40e26ea205c16b00390de6109869086db0db44d940f181e225d21b6c9570c6a43da1a0cd470e0904560ea8883009e426c0c4811500410c3618081d505ca11340ae836d0ba10c0e00e816b0482142c215841b12fd0a06107820b11120afc2ff40f9829603e213fc32700390576108855f041504de40c888881b7075406d9097001e082c108819d22e503c637789bc81df10845414075981615dc8b19112806f04dc0dc828080470e641c68d5c803b142c0b8801d0816008c01b8b0909222bd201bc023123203c41e2807501de007412e81e30a1605c4186811b04fa3a240c7810f15e2023401f842b08363d9c72a8073089200da078c0750046007428584cd12e205c40ae80f084270b84273413581a626a203ac50b003a01d413f85f3113e1e043274075804601d448c40fda3b6084c25484a70c6203f432e836306ce40aa03ac023026a01d45864135803a142c13f40ef81de0074285813506d21afa09ac0ef003a142c1bc87991bb903be011891901de04d213ec507025a218209ac50b003a1aec33583031bba141c18691e5025a475c43040ef826a0c0c28586bf003a39a4266802312e219b418791e503aa0ba4285817123d22e741a080c306fa3f840c7823b18e60294077815d8dd6210a09ac303003a1ff43a9862d044e43fc00e83030ea61ff41138191061e0754174850b085605742e685a704fa31cc10680b3045e04d40b844e79a8e1f6203ac41b099a13bc28687830f0a3f8c3af8aaf14de01d4536436989c644e2181c0231232142c1b486bf1cd2142c1b4801d0606142c00e86bd02e22e7435f86bd0bd218dc3994369803a142c08d8171025a141c8f482e90ffa09fc20586bb1cd20da427384290c62196c27c86050a523a221b4c023003a142c13f86bb1cd2))) (q (q (ReplayFast.packedGroup 6 0x124407f871d125649dc49f425989d60b54266850b063637a439e848b0912374449485ef194e24ca0bec8a704b2044c21987bd126d02ee0be86150b5202ec48445a98c2a05f42d480bb14cd16a608280bb09d60b4c3778ad70d46030434385dd0b522af230ac61511ee18540be890905d60bcc47381d10c761a8c9318c150f9e24c231dc2d312a6472442e86690e7603fc63586f48c2b05f43028a6706261f9c38e8a0523863f8c3c284eb099a3eb4286848305ee03bc54483f71545067e3e5887082fb067c30a8a6680870bdc2658043090610840be46158c2a0c261748149061209444059213243608a230ac8f7154228142658fad05ee20bc551419f833e041430a863b121118a631490f08c770bcc56a8dfd1046104421184210b76120c5598abd202a2b0230ac19f0c2a0ba408291af0c6f120c49d46318e0e24b20bec2d509d60c6c603882302fa1cea30ac19f020a0bcc275865482fb1f540be460f85e6106c6fe417d8a9605f4348861d0c29067e30289090c0a25cc17989510636132c411829b09da37a40cf82a1194e24ea302c2d313e10b5e266831e83470c440d1428d8b561d02127c4e103550936715826b1e4d02be27e866905f2074416b8c190df23eec3ea86f512ba092c127824d02320a3430c86930bca178405741e5a3da32d20c9c4d90cce1f140c981e5148517ae2708b348b7b0bd42cb4529824a37aa141c3f121120d4443140238506008c2944283870e0e4c1ca8d5e84af35a41c08d6282ff01241ac40d1895e1a12067c257021a45e2057c1d105ae0a0c0578cbd0b7a05fc06880cf0d9917a626989ce85331a8c391888d04be0abc1568db50b860a640d9869b0ae21972251c723108108fe7f1914b029e128c11f445b915213943358ba9044e40fc21a854f0d2e49f422d82c107cd05de189817683bb13945d481dd053914ce18786a30e4614cc93182af0bd2089c0ee81b28bd31a8c6da45338a6617ac3f141778bd205dc56645ed8b86172414e41eb83a2020c5f081ea82bb00840de815c846708cc7324297852e16922cbc2d30b2d0c2e185907c8bd31ba414889f88ba7042c087802081fb1ff407e4177852a27420bac17502ee1bd22dcc60705b627920c7c18f0041169e17588868b37136c22b4597a1f60a3c84740af815e444460c453789ae3e72294cf61071e35a226ac1d5060e206a256c7910f1511fe1dc85750761115607a84ac888b181c1488d90885b04645c0440f81de23c2205c4cb153508ce7de823287cb2c9447b43d3a16e2e2c3d943c18afa17c21c8c29f0e1d068e17486a3182a34542e281a28117104c0454191830e19b41748af303ae0c2c1288149243606440c7829d0246271468c438583b60ae205dc251061205241e981d705d2486c05d4371983223721b7cac116962b4a05dd213017608a4091914286db0b5417b8ab506321cf43ea87c917564172186c30d126d0cce35891da864324c48dd8a3a861b470452042bf88421c0a15cc30721250aa617084c90d010a9e55c80208513108447b4283983202bc8c842818dfe46ea139c5e7082e317212cc9590f1223b2120c9bb0f1225a211cc0ab015e23b20aec4e310610336066815c8307060c2d2420988360a820fac41b142107ce139839083bf0ba444941d98222085a0e7c2ff164d04d632c8134820b004c08241cda432234a032c065225106ae170864483471a8c2e941a185ea47d20cfc2e11aa504d60d8872a816306c405840f985e60bdc47e40db88262ba2045c2f90269020e17991c8809f20f45134043899614da00ec3c103bd005e16c90ba802700741728013047a0c04194801d0026142c00b80430a52103c022c505046e020a021c131035205ac18081a713c2255c44480f9212e113200bc013003a06a411e833102d60c040ea82e50a16005c0458819008a1adc27c844d041a49bc0ce80430e51011611e833102d60b940d380db0619005e00b801d002608f4266833105ca14143538083187213b450882590a1a013c3c280a51fc61df40224189825e01a423c408b804a022c5a6415d91fa034c466413d8aea11da01bce6511f1004e00e816b006e005c172850b0026062409e815d1816323c098916f08fa12cc25a84b70b0218ec144888903ea073a09ec189002600dc00e82e50a16302c4d986b70262138c09e847c831300dc1904013802e00740b58037002639b40c44013802e00740b58037002606264d98444802700dc00e850b02d60dbc0094087807e0d72009c2e50a0a020c320857d22c606ac04385f1002600342d34037803a090401b8017031205ac77c830502ba067c0c39228833f1a1c00b926915b9062600e8241006e005c28582a10551057646388f712a61f5c4984037803a1f6c01b801d0a16090417282ff034605740c48635081d062632780b503120a020aec24105fe18da022c345121900de20580df006e023c01b80170a1610b420e81c312ae3d0c4a74037803a090417282ff0a16068c0228037039a16642cd808703f61adc09882bf041a16ec27c80251031021e0ec85f0806f06840d1824105ca0bfc003818b0312006401b82bf02ba0b2c0d9825700420f0405182090b720db44a285f2808b068c00e80170a1610b420e89272082011404389570b39021e00b8597092a253a022c47f1d8e0e1200bc01d008a22dc0cf82a7002e) (ReplayFast.packedGroup 6 0x115201ec03d033a4512272c48b14b1123e51488dd115628720f7c1f503dd090612089988807292c2418a4e85d7287c2418a20842707d4286410f9346120c4d5403d807a0bac335810e81fb21a4330403d807a03f4473403d807a03f446380fd099a474c24789511276199c109834109e2254c8d38cbd08060ffc28687830f0a1cd47f184432171123e2db848f05ea1f147dd8fa302321eca247caf50906123c57084e515f916de44583198c6e250a07ec319099a470427884750a921d9c0538483143e2924171841b01f9152636f8a5c89cb1ff431684e50ea50c668e0831889cb43fc11344bb882207d4207c707041109e62858279014d0e16241848b148d0c6601e896884f3122c6e842258836032c4d441c9834e042c2e9411b8906122c5b3410f834e042c2e99188821705341c2403d807a1dec01e810f02d6142c912811b05d6042a08dc16b007a142c11b8a78821f00f409581a70e1a2bc406a85d28217094444b403d84f205ac285810b028a07240ce81450352202c13d803d1ade046c112410b84a204ac0ce81a702d6052418c919f228a1c74266814701fe042c08785d310c2076c25a8549059a103c241831f1275103e26686fa863304ac0b58319028e044c2074319825a0c6408d41c984f6072435d866484fb10ac1f7411b823609f2256c347206a468c2589123238a050c046886084f319ac1758251034e2bcc0ed85d304f1096612c8af4881f1c742858b5f1302122c24182f7099a37447d68a4686e30dc448942bf81fe0afa15cc58108f909de128827705710f0625687910d1a19d21bccead08c63dea16ec4a923010afe16e84cd02a5090e50a8f2a81a33f8c266877d229623aa05fc06d0b6d02b64a991c114b9022e33682e309ca1a9c06891ab078217b405f4037820a068c05d80371356022c52680ad1285022e05d81a30d1200dc4d58b41014e1a044a180c506f247745ad4037834600dc264808b0485093e1e2829b1fc61f2460c920711d5090e3448037034602ec009824f0486231c4b487bb1375093e463896908420afc8df424380261a9c1e280bd0a16104c2148f291b4500de12181a3006e1334009824f12610da622a815e849f13c489687051fc60c8201bc1a30d12090c01b824f102a004c20782f909e2034c0b0870506823f8c30291c314b5093e3448243034600dc009868106d2093a1bcc4f1225a1c142488fe323862962127c24f0922103a127c94f172230c452c40378346223c4458013102a093c01b893b2382291201bc34109221b2c01b424f971e12445b442438d12068c05d82430026093c40a86810026222c4dd86a109da12ec34b91c1119a0bec1bc46a18bce26f2121c2430d16004c35042438026090c127c8c3107a2592121c9bd111e1adc35e84cd041213b4121850d049e1e1235ec71b04851ade00988cb238225b2350c6970d374704463469791761bbc4b746918992022a342c013123a2f2c46e434185c20d02302c51912b116b604c80208977231437789a6881f14645b542bf89de26f2121c9b90922268a0d1ca6701df0afc05d86890486068c55180ef06570b8c898832c83472a8c07784ef09960b8c0d180fd8b5a1432077c40f099a03f44ba85ef097603bc17e84ef0e5a143430c87831f760cac4ae40fd881e2a943588b4b01fa2a3c2418a94881f25d4502869111ed0a26144840e81df03bc3408aa084871a2415f86ab04861d6c1e942438d12090c15f44bb91f62d2c47942438d560c144398243084718bc0e086628633043c0a342bf86321a1405d84bb12ee0b8c47c860515160afc503810509e2132c2d684890a1a29f420884210e0e2a1215fc8f909e20afc8df8a850822108c3838a7c8c0b18142f7c483020916b68988784897717bc34284bb140a19cc5e584950b5a1a4e24580a68b5b2a0c38d8a7a897712445444409882e143218cc685099602ec4ba84f10632214c53a82f505aa16b47d18161081211547f184ba88130b5440f431981761a144ba84f10996213c53982f505aa0c642488fbb1f46058422a8fe30e021cf43e984091685115602b845502a51a46065841b0f811a163428a9f09162a4a344c0bb1bb91a16550836910ed068e20d88bc8177068c05d816b14e51a0627283328c0b181447c41a3834602ec0b58aa88cab108455e45b7894a42cc68c41a382d616dc05d865512321a0438e848b03450646174819083471a140d18b088d0b1a0438e84eb083613342868785240a2c2a2dbc16b017616da340c01302d616de48c883d1449013e027891a84cb1df490380a504c90f061e085b7039d197656f848b09122b8a32ac16b01762c3437789188c9f152c406461585d246ba1fcc3f90fe506460c890ce83af0b448d8417d83ae426a05dc0bb02fa23da05dc17d01761854082864589162a7a31dd1bd228118568e08a048c0b470450345a9a386281a0bec17d01762b4c30284cd0b5217bc46d45a985a613b417983130e2e21746f4890301fe122c24888a10e3a49dc482417d8c0a05f405d894f092216a41b4893a8b530c4c38e84eb099a142c24584891ba224a41698ca71f3e2a1a12cca450e722daa0bec0bb0c0a16a4179817d020a004c12c417d8b520b54266831305e60c6c39e87c9129e0db4245871d0ece05f22d4c9550b5223ac2f7c48b020916a617983130f72217449a848b092a)) (q (ReplayFast.packedGroup 6 0x42b40c982af115209d480983bf0b11064e165921f0cfa48aa05fc50b018e110405f813f190e1164215819b03d601ca096c04f025a02b2068c0d10402013c208840f12a1034626680c709d60b8c06880bb015a14343c686d9123218bc0c940d185c6080406880c6842f138422b8459086e0d4c43040d1807a0bbc26684eb015a0c44336804f0a1604a438680d501ae06f4286878501a2029410b8c870855085e056870d01ae013c06a81bd0a1238441a980cf10c104a60a48129050a0b2c0ed81bd042e048a171c201018e13ac17141cf919e1afc122812b039e05e2171c0ad1a3200f400b84cd009e1384285850d0f0a3f8c06880a502a603fc6438459219a10ac5d64201815a0c44284804f0a160fdc100841104120d1c12584a50fea0ec4912808d011e42b469d85c907e1092e1a3812d04961c340fe90ad095639f2125c12902864712096cd190a1204b409f8111021a2182100c04f015a0fdc26680c709d604ac286878d0db2080405d81931231080638680d701aa06f41fb8c870401064e3f5824a82f326542158f171e4611a473c415d89c2130c1df85ea825b116c15784590a9e0d4411340ad82d6013c0bc871d0a0e04b486c82e3015a05740c9841b099a1864277850d165e1e147f191bf091d064e171804f02f21c740ae803d002e141c09690d90c3202b4175876901b60bdc82e87d90faa104c4708903144636ec0c942eb85c6013c0bc871d02ba141c09690d90c3202b42668b2f0d0a244a0aec04f02f2057438e42e382d6013c0bc871d173e0b7e219926909410576283812d21b210cc23c81490cd6138c82d8b9f019e128403480a102b90b46476842114810a06266803d11da290450c827d9626143211cc50d09121044318417984fa07d4275816b047213348df850d0f0a3f8c0bc8281228228ea140c03d143a2c74504417982f220cc186423982d609f40fa84eb099a14343c28fe306e20b4c7ce8fe5047224da13ec4eb02d609f405688552382289213ec16b04fa254c47b89190eca239a13ec04f09d605ac09580cf099a117c4a9891905ee43b442e8411041203fc256425989c2003c006811106a617ac0a384b90072023413e424188362422100c48b091224a20f5cf051e2e3c8c714848904ce08020ebce7908c63c5a0e3ceab08c63de2087c6a3018234742d7825e81f3122459640838bce23da027c04f0106096402781c70107043c05d804f01f2075c1208083099a07ac18f4083973a030c47188f305e6457404141d781f2075c120c10f01760b3c02780c709d609044718a03099a09e617985d88483470449d410f809e043c120825982d6287a120c04f021e071e8e081c6821f013c07c877b127613348e08a47063e1e3436c850f033a271a027c0f9021e05ac120849104b2075c0278a7484b305ac3bd891b2382289a120c10f01f2131c12080bb03ae43ec7f1873d0f0a124418f824b91f20bcc0418dab11d1090608780f9008b01145ce422383a643ea0f5c2cf0f0a1e347f186d9063a21c414885a883af04b43168aab039f43dc51640f982d603e412c80f91275071e0b5891481f3131c07c81c721f63f8c3c2816b063e24620e3c03d02d623fc8e08a08821f05ac241871c81f3043c05d90fb1fc61e1408384c7063e03e442e410f838e131c01e810f02f23f8c39e8785063e14440ce88d8838f0bdc11182f709de131c42384ef098e00f446d81c70a1a0bdc277866905a6131c42e831b08861cec39a87d507f1071e17b89cc82f300f448791c11431043e87d890f17362862045c41b141d00f626681c704ba00f401b80bb0906268c12e803d006e1224087808b01de09e40e881c709d602ec0898b77219a05e40e782f305a2020c6f481eb03ae1cf420885bb014a1f248448240839f263c4c385bf190e2622087c25d007a00dc0458279038e117c05d80ef021e2ddc93d81790b7607ac4c6408b85c609e40e3825d011600f401b80bb039e1aac1828daf09060cac8e088c4839f0b8c12e803d01de09e40e881c70176073c175915b1376092c33382df137a0bec14088c685d7097401e80370906071c05d89a284f318dc0e3c25d007a1a2413c82eb04ba022c01e803705c61aac18283290906071a195cb77159e45120e3c25d007a03bc0458037070a199449d8b77038e451213cc25d007a1a24175827904ba00f401b80ef09060b8c128915b070a24fc195894085d7097401e80ef05f2022c01b84eb08be0ccc3d9862f0232057c2448fbb0e760f4c4ec82eb143643dc8a243d385c61aac772842307a50cce13c825d007a022c01b83330912120c28586bb148a451488c8a2e865f0cbc898433384a209e412e803d006e117c171915b0906100c1958a4884f3097401e8689039f022c19984af0d021ac4298866b0cbe199403c85d50b66073a045c25d007a02ec0458605006d022e045825d007a00dc0778113091609e41c2894e84f3122c266848911d228c436d8c871479075e0418be103ad022e045825d007a09e401b4385907246a213cc45f070a470413c408b84ba00f401b845f0176268412e803d0176142c0b8867504ba00f4077803708be142c346869701163e9c7cf88291ba11a5e22f850b16be1c946e8468d84ba00f424580368ceb097401e8385006d18de12e803d017625a2302c48b137116de39d873d1fc63eec333816102ea) (q (ReplayFast.packedGroup 6 0x5260fa80d11611046e08d81bb009e03440fa812d059e064c38e84cd01f2138c10b87850f1a3f8c36c824b10e245040a48a84849707d44a7412d83261c7427584cd123604b4575411b809e046c0824245a2822a0a0a4c1d5248e0bb4188814910322a4210fc2d911dd07d62458152837703446ee41938026013a07cc0f901a2013c009871d09d606ec0c984cb0836074e3f8850c8327013c068801303261c720ddc0f901a2013c009871d0906122c27584cb15ee246c3fd8aeb13da1e147f182650cb903e602780d100261c7407c8955099a0c7c3c28fe321f620cc5b68b5504ca122459940f981a2004c245871c81a70c140d4813681a3013c068823d0662154402780d1047a0b9477280d101a6013c1208013014e13ac266850d0f0a06ec0278013014e034c2458ad881a7034428580f90d4e034c0fa8429009e08f479240f981f2034402782e5047a3b942668105042e1e140e98192842f13ac24589ae83a73f8c7fa883316a103e6068804f05ca08f477280f8826f075411e82e5089a2d3409b40f9809e04140c980f9023613340e982648327122c4a740d182d603420a9c105009d03460a980d10d4e142c06f81f50852380c59283e512621a44463415381a2034e3538687042d03460b5804f01a2034c355824c81a7004c32280a681a3013c1228013014e13ac26580d10ff60b8436e841b133214343c28fe30f921df40a984e7014a03fc2dd850b043e064a068c2e10996231c732869101a6034417c8705068224c449389a90f9224ec20886d4848b2a844dd8951047713341fa4219884226620f2c1250d8105867dd87d503ca058410c91a681831424060830b0d7d089e57a848315f908960d18ad11511080616c87850e861e320f5c5e714e5048627784cd024107861679044821f043c2f541cf85ea27d20aec2f502b906ae0a584d482fb068c532411f83c6047a01bc25d006d04e6059817c81df0974077411584760452094c4d10271013e027811f025200f44b484f10356073c3c28fe3049e22ac0f041ab823e06ac51d41e19066285a094c1e109c604a444a8245023e06ac27881eb05fa133411288e68357085c0d580a703c2251410041ab8496085c26681e109c2047c01e81ab068e0b5c3c28fe30f9209941138a1684cb455407f8c86849b18bc32f41ab8402092c10b81ab099a04a408f803d0a16282c519831f0836122c3c28a3114461aac5ed424b848a13c410b81ab099a0784270811f11d6237c104c707068e104428687851fc61f241134201848a085c0d584cd03c2047c1258209068e133418f84e10f061e147dd8fe30f92089c100424b823e239a122c04f023e25a2104c6df146906ae0f0804f023e06ac1048217014e09144a284cd092a23a436f8a5e848b12544b54217899a013c08f821712d21524473421783c2138444a8128841306ac08f84e4835707840948b4b099a1384027811f0912029c44584ed08121e0c3c28fbb035608044b641e9814a16ec0f4420191d61f34530411f823e080426684f103ea14343c28fe318320c8208fc11f0412078410b824b24d21a4a08fc2010412078410b812904960914126848b238213342788943023e0afc93b424da382254a125d1c1129d091627088948447122c4a14209840213340f0821709e208245e58223237e14343c289311fc61f242708347044f09943194209a3820822111c4110e0e07d210bd1c1124e085c10081e109e22f2c33985211262088c24480a68447138426681ab0f0a0a842864217842e080424a84f10a42253a10bc20109e21484104c1e102522d2c4a84201809e1a6a0f0c1e103b629120fec421237907ae168828083b7076c0f0849114b1076e0f0812903b6222c2418a4c83b707840f588e703b629720f5c1e1009e22ec01e8963098e088a0f0d1c1127647048e891c10252131c027803d118e13c448484831286222c4a9811f21f5076e26386de83b3120c57a41cf8992143421088e68327120c4d14179855a0ac20aec2fd05f229da067c125019d04b6210827c8253013c6ee411f8df23f8c08f912682470bec139411f9f761f543ac410f829a057206bc619017d035614789fe81a30be406984171351031e7dd87d51656257205fc1a7060e14a401040ad849a3c22027c16b015a013c4a280bf03ea031c06a80bf017a0344056850b0852175c1228f211b1e0a6c06b80c301561f0451d40d7a44a2e9a06ac0d1017e02b402781f5017a142c214810f048a363c2458fa681a302fc05e80ad009e034406a834f01ae0df40b180ce81af1424096870d0246076c86680a281ab013c068811f01ae03540de8129007e0674904412995e2047e60d80ac81a3013c06880d501ae06f422c40d1809e02b4386813f08b102fe0b5804f015a02fc16f8b9c817f034420d811f017e02b4063850b039e091425281290d7e3c7409584631d0504a628580ad0c5e073a08fc03d017e02b4027817905de0c44284866d0252047a0bcc4e10a1234640ec812d08b2115c1a88435044d04b6086813f10c102fe05f804f015a0fdc063812d01f20d1c095870d03fa42b42f6922b2026212c1de829c81f3122c07c412d815a1424027812b023f1c3406a80d7037a085a05fc04f015a02fc208824b041102fe285803d009e02b468c88cf018e0c443368149025a091408f80bf0e1a05e40fe81e1068e) (ReplayFast.packedGroup 6 0x19a426c87c51f761f544ae8cbd1786469c233858e81e3004c56540ef96060bd426c82d315fe16dc0d040db8d2a007436940d781ae2f9c7a586511f29035e3248be70cae3d32068cd491e0a03ac6c640a381d2376204dcf071e020e340098f071e02388c3a284492049022e0098907122e0a444a44081802605a2027c249038900be009802e80870dcc040403d859e00de27b87128027010c01e803703aa004c02782e906122bcc916880a809f010c01e803706623772021c0430146022c01b804f013605ac32589828087028c265808b023e054c04d80d715520db402140a381162b5405180d102a61104045848b06dd034604580d715aa054c275804f099a022c73486550a1a03443c240d781162422068cfe3009e022c7348aa922822af2051c08b1582120c0a9409b8116034456b408b811600dc02781530146036c078809b047a0b940b587e1137600dc18084cd018e1be40d48345014a04da04dc08b0146036c027801301e2035c04d81530912089c0778ae081af13340a98483009e00dc2858b0b08ea26ec5b480cf0256096420d837d165e04e406b40f182a612242418951127603bc49340db814613340a984eb009e022c01b80db01fa03c411e82e50c963fd40b587850432143207ec08b0146036c027803701e2192c0b588c681e3022c05180db02a613ac08d82f7040207ba06dc951163a2d42051c1530912034405180db03262cc4077c4e1099a054c275820881b7022c0688b9281470b64266815309d6022c06880a303761fec5a940a381a22d644ac81fd050d026e17b824a8117054c245808b006e013c11e81d506022d940b580a31cd23e7c09088c9163a266a045c4cd0136013c17680db01de022c2718e691b7a2ab42e2822921e203f420e8a0e8117054c24184cd011624ea077c04f02a6122417681d909c636f455685c5045243c407e8ae081b7054c245804f0136036c73482f7099a13bc7cf90ec81b7054c245804f1cd204b2051c0d11721026e0a9809b09d6120c24484cd009e03bc06d850d0f0a3f8c734812b099a455407f8147068a029401b804f0356075416c80d103761c3c59e8b1b011a18ac866837d014503be06889bc81370564278804f01de11d4734809a81df39a40aa40db81a2106c4a940bb86ce11f204dc0d1123e233404d8875126d00de0a9803702d600dc08280ef09d6036c05d804f1cd203c417b8123083613340fa8aa08247036c47b40ef81b603bc47b410581b6062a078c0db14e503be26684ef01b600dc05d82890a1a1e147f18245043d036e0b080db0dde03c206dc0f101b600dc05d80f101de00dc05d80f1020a068c0274105899a13bc0c7821281b70bec08284cd0bce048c62e89110822036c383819e834739a44a8419f809e39a448e418f859e0bec6e34105809e0414241891481e300dc0b5804f020a03c401b80bb031e067c179860f009e041427584cb0ce6097406888b3040208e20cfc18f006e077405d415581a2055448f418f81e2013c0c781a3006e02ec26682cf033d068e0688e6912b1063e01b816b009e03447348b1081e300dc05d825d01a21334027810509d603c40c789fb08422d4a0c7c10509d613340c7416182d600da078c0d1009e04142758037017603c40b5815581a226b457784cd03fa0d12078c16b123d03be2f389dc806f034401b80f1118e00de0aa803d05d203bc01b8161235e06dc36584830e0a068c01e82e91cd244c45b441a3807a0ba48d78b3882ab05540b081a3034e072455084cb0dbd0726734804e834f062c0d1c23b02c1064e0688b6b0bde076a0b0c8f70a3206ea0aac16102aa062c5418b1d0345062e0688aa282ab064c06886cb036e032438287090f921f740aa86730996029c5a98abd110230a48d382db023e187430f85e10cee19e4306874082ab03240db818b18522d445a086190c36120c244804f169e2ce458b84e321e205520c5c1b701a22d4a0b0c8f71262062c17c81a709e206ec333890905b60bfc0b082a8837703444a941a78326250c245894f099619cc27880d10a16246435d82d5031e242476d841d018e1cec0f0911911ad062e47b818b12a2253c0d389191696064c18c41a79262013c1768193128613c4264818f12120b3c2418edb127610740638dbd0e7617140f085cb045243dc46b418f81a2243c04d89fa8317064c1114149825e11ea068c66d02920c3c068803d0217479407cc2e90216072486781a7031d0346027814901f2041427581d315aa132c48487fb157a06ec23a8983048214343c287c9081616ec6678fe30efa02943c686d901a2142c0608c1b0ef608bc35f8ad3041e2024287818b13a5074e02781d3029214cc07c810509162b4a0e9c1bb01f203440c9871d09d62af448484c9084218ea0ddc0f901a22aa20a4c0f9017606ea07cc1bb01f205243bd84cd01f2013c13182cf020a13ac0f4821703a60894179824b840227b210bc04f020a120c26684eb127623dc17984bb03eb080428641e992a209e455041d38976074a0a4c0d1037605240eec2d9099a013c08284eb0a16076448c811b09c227b43c28fe30f9218cc1a281e90cf1076602781d90209052606880f904c62c2a08dc4cb12321fec57440f9809e052416781bb01f2046c0fa82ed0b9e22a412584cd063e1e143c68fe30db20d1443880a5153e3fc40ee812b101d))))) (q (q (q (ReplayFast.packedGroup 6 0x167c23f85a4831f16d41f9415f82be0e541c9837b1ac9057e12b839907063dca0aac1eb161904a652b8f3e81fb11842318eb281e3137c55640ef9e663d141e58d98815f13ec4094095a30e49f41ab403781e200b40c780fd02a62ba404a8b41006e05b40948998806f2ba45a7815516a600dc0c780fd02a605b44cc85a705ea13dc0778b50806f063c169829513d605b44cc8037015d055616982f709ea45dc30d87df062e1b6414a887113d602be0ce8a82812b00b40c78ae9015e2d3c0aa8b53012a03f40a982d309fa1c4c0988a83227e067430c89eb052a0c5a0aac0fd02771d9c0a940fd84ba00f40c9818e807b054c0c7802d01fa2d040b68999027600f454140fd831e02540578b4f05221e6c01640af81fa02ba09dc0af051e06744f5412985a6063c2038b5305fa35540aa8b5081fb063c2038b5302da266407e81531aaa03c45a881a715d103f6098818f09fe18d486c8b3902da26642038b5321f61be47dd8cbd0326063c0b68999051e27ac0ce8a83019200b2057c0f1015e2ba2078c16f031d02be0c782d302da266417a83150e763eec0c7816d133248cc016409582da2662041c6af207d00b601688c702da084a016c21302de00b41098919059e020c4a984fd012a253c148878f0342184c2f48943023218645c0893a812b084c09489510d5e04a44a8808312a624640168801012a24ec81f882709460ab44738931039e02bc09d4095842604a44a884df0c22239c04a80f1033a23da078c0830e4e254a04ac919005a16f446b40838426020c203894e8107020c4a1891905ea00b4109844512a21a9473640838426246417a802d0106253c2228291090e254449d86a5231e239c04a8451178e24c204ac8e7123208cc47b4083880e084a016c0f1005a254c04180fd11ad020e0168953012a253c169815309fa0a543098b8d0342186408c913f010503f60ce80fc805b084c016816f123100b610981530b4e00b44a8409582a6084c6aa8951012a04a6016891881fb146447b40f1923202560b78212805b1364170880105ea0c6c603869d0e761cf42a58fbb0faa3f8c3be8825005a03c44a984fd0d1e469c4ae8cbd0ad617e42d5805701ea025436640f185ea0b8407e831b0e7a3f8c39d8fbb01e2136410988010352250c27b8fc302be11542038129129d06a6170831b0e7a084c3fb893b02521d444a740fd85ea0c4c078821315a2111449d894f01fa14fc4a940f1842603c44a986a9129e136435689190fca0bd4170880102520c6c49d873b0e7a1fdc7dd8fe3128633840c4c4f706d103c6170867304260bf407886b5123203f449d8ad102a605560c4831a81fb246417e84fd0426200426d8155128606a40a982550d1e469c30e80fd03c60954347856b09b20b8433389a506361a74306873d0b561b0c7f186330f461df421785c1078e1c6207ec0fd11cd06a648c81a783123e0a078c68b12a2136410986b9129e069c49d8155128616e440380f0834f0b84568910b02a61f2419641a38346041410786b102d1068e0d18b090d5e2c2a0d1c6b50d662e3a0c9c16f15d1064621281208313094439d832f0e7905f60b681b682b306dc0ac816d12d105660ac88e7144a0bd40db840714ba05f452d8d550d5e054c0c489c903221c147f190fb106629142518a3a83231c7c0ce8a04831306dc6aa81530d5e1b9c2cb873d148a3f8c2518833147505f64738a25066e281441d8f8282b305bc0db408b8116084a042c65903d100660428019004b0b1415980250b76083490840c1829612dc25e814d03120082045c32701d9004e08280c10186022c009815924a206740be415984020a440e940c3805e084a060c171020a0b4c0ac8c1b018603044058d190bba08dc0be8a9d10e103060ac8c1b018604141698191018217b40c9927f033a004a0c9c10505a6056460d80c30322068c16981a703ba064c01782f314e207220d1c159020a306c06182d3032203042f6829124fe054a060c1590102068c06081a703c21f0c2ee82950f8e1f4c0d4819d0e421b6411082188323056408281ab0102068c0d3808b052a044c0d4819d032208648af81c48357041445880131cd206740be82f310e21cec390821b03a206ac14881d482b30564111808a82fb064c148817c82b300bc10481a7052a06a40ac8251033a08643b28c25038908261118208845f0eac01f835a842b160c10a42298cb2087a0bbc38d0e8a402c0fe415382ee054c4c1417781e22aa417a82d31f822422078c16f01e1004e0098176844f004c3bb418180260602112c0130901088e00987ae81db004c076421f8026311210cc01311e9085e00988a48427004c4a3420f80262e12104c013122d08060098b4883fb004c24c41f5802612720f7c013092d07a6009849e83c3004c49c41dd80262d8a0edc01316e5076600989b083ab004c50941d380262aea0e4c0131599071600988e48377004c51c41b7802629420d5c01314a506a600988d4834f004c4a441a38026252a0cfc013152d064e0098a98831f004c5a3418b80262d820b4c013170505860098b8682b3004c4a6415585fa13f43fb87d90e0a2f0c0af86190859054e009816d1595017602e8f9a8293198435c41378722369a096c6410291048e31e92548243137c357851c823f19bc33881b28237004c4fb410580262c0207ec4f505ee) (ReplayFast.packedGroup 6 0x1ca10bc2571d8a074c76481cd1d861dc40c984e103a201cc1ea8625113a315412c8217014d096627f9076842f085c8874251807e094212bc5831a8909461ac852b1a89085e22f8216849f3b0432b8ecc849b19647604241828a386211dc4631d8a117c879416d83aa08ec0b68463051639820b6c35f00e200f40b6824d02bd05b611d828b1d9a05b476183a700e6156401e823b00aa3b040d0816f0cae429438e81f509fe1db428e902f048108fe2b48653047d093628d8ed08497034c2024245827e3862120c2090ada0ff47658dcb0d2a0c8a11fc1f5047b432c104423b9d9e1edc11242399d9a06ee2238bfd201607a20b6c16d0e9a415c766844703d2195c760416d97fa3b320b2c56d1b9e3b2a095c1b702363b240b28ec2818706ec11d873d0f9208e4520831305a608f41488a0d02da1d9c4b280c30e3a0bd451f910b025508f6470823d13e6259211ec16d037508ee0dd816d05a6381c4b242398a7623840dd873b047205b44b242399f760bdc6d341298e92118c094410b860e042a11ac5d1034d08ce8528b3684631564803414b829a052c315422f85da13e46394227807e166c1ab4223844607440e68f6484473d740a48f76844305247b4421d9e26073478c421b83a63c3a10ccf87039a3dc210bc46310de3bc4762407f86e601fa109c3730b0d07f61b981fc83eb0dcc0fa420f86e60d0a106c373067d07be1b981ee83d30dcc0f4420986e60d82103c3730b21046e1c7811a84030e3408d41f3883e046a0f6c419023507ae249811a83c30e2408d41dd872a046a0edc48d02350766242811a83ab0e0c08d41d38702046a0e8c37b0235073e1bb811a839b0dd408d41b78732046a0cfc397023503f61c9811a814703f4051412d8a0a04b2042c3990109066e271917a8327156411741238a0a048a061c5a7018505f60be9244831735540614115822a40f20b8c11f0bf505962ac817e82c700f4354875082930e1c08d4127a08211f2053c0c50e3a46ac053410f8866162c86c8127021d045e313885e8203118c2308e8081f715cc30b40d19cee119478d40a39d3e11947bf4013802600b2017c46d08e60f9a009c00700964864820839b0ac2160c08080fb01462e9c009835d2432160c037802f01a2051c0de80a1089e03760c9803c81a304fc04fc457008f136c01e402f88664402009c0070ac2012c90c8583020241041cd80fb01462e9c0378013033600bc8528193008e130c81983bd077e41540d9802101ba05940b1825b046207ca023c00700964864820839b0ac2160c08080fb0146004c0cd802f214a064c5d384b9008e2ae488040478026066c02592190b060404820839b01f6028c5d3806f008e05940b1903308d6450a023c04b2432160c0809041073603ec0518ba700de008404f80130336011c0f9823501bd011e5d3814708da4402009c0070096486482083470ac2160c080839b008e03ec05180d1174e07340c3819f0036027c050811702e212a425882dd0b8e222410385cf150210e42fe82cb0cc2011417f801301a618e40a4417187362e9c2c1806f031605c4239814682e30f9c261833509ba0b945788170833f160c080839b174e01bc0ce80dc83170e6c8808ba68147012c90c858300de158400380a30132008484f8fcb03160fa43639032831710ec21e80451041028e023804b243203ec2c1810120820e6c05181cd033e19641b981ad00de062a0cfcde11a9e03a478f41938b0601bc500418b8b221e7482b916703e9028e78280a31a9105ee311817b1a7235da0c4c1930047008c1dc811a83030f346f6417d89be030a0bdc0e901ce34ca0afc3b702be046a0bac0ef1b2a0f246cb416b8782046a0b4c0a10a29046e0a7811b15c10586055821c829f05bc01e412b86361cec333817509b2211439e8fe31f7606247e1411b81da264c082c87f005903b60b6803c81a712a491f40c98d8218aa045d1d506ad0206187919880d308f417282a50aae419a027d0fb1fee19ea022c069216500f6022803d02e10116016803d03b2013c022851902c10116016804f008a05a4076803d03b2030c0a986a7041e3fa456887c703163eec4a291a903b5013e022816901da030c0a9819f009e0584353820f1fd2181c3e8911b0dae06dc419877d006e0294069404f8116067c0228169007a076406181530d160c940ce81810df2046c17390fb10660a4c0c5803709c6013c73481b6809f078c0bd919d1d8101160768313007a07640618153042e191c35581a302c21364022819f01160c9432586f9237606da022c71f01921c9441587051f721f242f085e5240e17d42a591050c061de201ec045033e030c0a9816b005a041416782f310e2494439e803d1fc643ec0c5804f041e136434e877d05562092027c0c302a601140cf802d02d6041416788710e7a013c0db92511cd200f2027c2cf039d01160ce812b008a076c06181530ef605a4243818b005a05ac04081050236143c39e8fe3106600f473481b703da013a095c16b02c2030c0a982d9020a0bdc8ac802d044e04140e8812b0186054c16c90fb1066062c01e80cf09c20964734817d10c202a42588fdb029d0746061815305b205840cf816b020a0dfc43841cf815208fa0e4cf03038b118c73941ab8a5e16320d4c867116a01248ea4177889205da0d3c5c9156d068601f90f48327)) (q (ReplayFast.packedGroup 6 0xc1617b868b02c6053c2dd82bf0ce61ae415284c50d39058e07682bf0242058c4dd8163005a0afc090814f10fe2c2a0b1c02d0b760c1c0b189cb240d058e1838163029e16ec58682f506090c1e0b180ed137a053c076898d0b760bdc182c4d90d39088621982f882df05bc07e82208373057c011866b057e0c141a58365034e20fc0dc430584fe49e213ac30503a209d2182cf2f039a3ce203dc07b03a205247874099879e00da01ec09900790a16142803c83e707cc01e40f181e200f2180d0c9007905d60ba803c85ff490401e424b849600f2119c23300790bee202803c844f089c01e42f99cce00f212cc25900790bce813803c85df361c01e42ed8f5600f2069c0d30079022e045803c835306a401e4083810600f2175c86d007906460c8803c8243048401e42e7a2fe00f2172c7ff00790b8e59b803c85bf1ea401e42db880e00f216cc8b500790b5e2a9803c85a3475401e42cfa43a00f2165cee300790b26852803c858f42d401e42c5a05a00f215fc4ff00790ad6280803c85631a9401e42ad8a0600f2155c42500790aa6357803c854b147401e42a18a3600f214ec51700790a6e289803c8527137401e427582923cb2040c0810079063e01e857d09ba09d40c781b2849b186c126405d80ba425a0b5c3b502d509862ab8260843b087401e428f906a00f2029c03d09fe014a144c5a500861672143c0790cbd02660508099205909de16382c9056a09da142c43b080909e679a8f4b02ee38ea131cb250059097e583803683cf079c016416f9f1208047b24055807a015428d816e80ab01540b7825f085501560b78957026210ac13c8263028a410423e82730502015432981d31e8209f472640559e9e015472d42819f0a074c7cb42798262410410e8165047306847164141828206dc08d8f6a82df05bc01e84ff047214720b7c9570262410423e816f04e6057a117c1dd03a205246ad416f8262410423e895702de06b401e924104c6051413981ed1e8608bc13c8f391c8e09f6225901884f307340e98f611d4e393c72f810300e508be7bb81d31f11086e79d81931e5905be01e8131208211f432183030ba2255c0b780611dba02440d080390b4a1ae41178249043509ce2d280431ff909961328cf7036e2eda132c1dd01fa2eea04ac03f0129098e0a28edd04f5097e27f8131208245ba129cea508ca3e1a126c4f505ee3ecc8c941018b4a010c80340d182020342120d059042507ce26e87be83cf07cc01b41df84f6077c61240c3879e079c0614043848215642cc824d0382070c021407b9e22073478b4029805201ec8b0424d8ab2166412681c3049f41040b2c16503aa046c7af424d8b323ba2122c2451aba07547ac4245823607346b142418b3207b60f6802c8187030c50e407f80a201fa0bfc17f089e14ac0c0c241002a413a0bac6af04bd030e0618a3c81df03bc0c08174848314b41a883c2847b08f47b381dd1ac108f60a4811b1ad508ee73d80fd1cf108e62548131094e410423c421d82be146c079c0f303aa087211bc253201d08962fa9207192e193a10ecd67036e3e0210dc21d0402086a10bce8308c63c72106d00d02c1081e3b08160838f071c23284611d3907be1338e5282db1a1c01b41699b3a074c6d041659ac207346b341419ada08046b0412b825638040e88dfa825703f40e98df8823b04746f982011bf504760e681d31be903ce6b681d31acd03ae065895e80ab112c32b901880a7136c219916f02d2130a021cd4d02363c4200fc24f0012350c76080551d9206d40db801f1cc2014c07580430dc2415c11d81f481d700246a180551d9206dc00f8e6100a6000c11d80658dc607d202ac0091a86007c730805300aa3b3c43782251d8a01940fa839d07421db43ba8ec300e601dc372802b0e9e04749068e1901e603ac074806f1b06372c02085ac80cb00246a180551d9e08948208ec480ab00246a180651c32050402a812a828300246a1816d1d8a0e7411c8ec280cb002400f925880ab00246a1889d18aa07740ea811b00e63b14761802787be0f5482d836a803f00246a180550012350c00f8ec9004e3b0c08d83a100e601946c180eb005901960048d43004e3b0c08d801f1d920e84039802d01d20192013c01f1d9200246a180270012350c00f8ec9073a01560b68ec4804f07548b28ec4803f00246a1874700aa1e7c013801e80ab00246a18207036d009e0048d43004e091200fc773218a00246a181b703ea010c22f90f300aa3b12004c217003e0e7c762800902ca3982004c217003e0e7c76283ab1d9215a4004814100e630743ab9057049a07d200fc24f003d05960a0807307fa0fec6e58ecb046e419200fcec30012085c00f8d8303de3b140b2820d04ca1d5a106c14100e6307473083fd00cb01946e54165842e050476181ef075e3b1403981c302ca0ff46e541ef842e0e9476481451c3208a4760401f9d86085c0048031028201cc1e5801f0892090200fc01f03dd07a60f4801fa0160832004cec10282117c07b8073042e445476283a5073e01147648ec31d9619641148565003e38646c180091cc21fd44374141842e0eb41d183a91d923b147618ec1045238641318217075a3b24760865907523b0c1d18ec50ad208a470c81411cc207d402d823c84cb415c0fa426388c60504730421784ae3b1410b81d10856) (q (ReplayFast.packedGroup 6 0xe8c00880030062030401a8e9301ea014c6fa805700ca195c7b44053874a0854789403588be19640fa876f0eda1bb403b80351d2a03d47b6874f04d6112c0008108806b150c22f865903ea1dcc3cf876d00ee084c2b2806308be00d43628e971d3239d201ac0351bb6373c78a4035842a375c6fb40319c82390c32c854303ea1dcc3cf82130aca38946eb8e44800700141d18011011a0e9403181450182050c076845f003200d432c854703ea1dbc81080530006083c869820a8007117c32c81f50ee61e7c3b787a50002000c018808100ca383a040c5470792084c29185650b82078c02c8d7f1d3235e202cc0b7017a0274177405388be07d43b790210a8e39447098b151afa397402e84471b62083c02b800300c900d622f814301820e9404683a3002200640a28e4f1cae39644ad865700a500662248177006a07f43b790210dda083c2a085550a9a3abc0618efa800b03040a18145029e117c040808d00320ebc1508095015a01642248177006a07f43b790210dda083c2a08555000a3a7c77380c38186168a002c035089207f43b79021041e15542a0851f0eda40bc37681770412001402d85391cd6030e12e819880b3396c22f865903ea1db48178e4d0ad2082402c805b1c1636a41158246815b020400c83af05423dac04a808100320ebc150845f0cb207d43b6902f1ebe050c22f85690412016c74d4095810200641d782a1028a117c7a78e3d02ee3cda00cc1430102023417d84b9095211f40608145029e0afc1d68011054a0fb432d8019052e09bc18186b901e2092405e801f02a627a40568f0101863632040c14308fa03040c180150542017e04080fd00bd020604081d102923d6a040c0811ec1005604a81cd04023e02007c00f002a024206bc095039a393410f8f80815302a451240c1811e015205dc1d31e5902567af81d31ed502060e68f7280bf074c1008f5880a7402c0fa402f8aea0a2200cc01102620c0c125817d0d71005e2198047057e005c1688145027e436417f857f003200ec06b826520b6008c0c081a880330b4409f82ff057e43642bf8111021a051400b82df008e03b40088365037a053400c8023069a047c06d805320b60274016817b006e02ac6d28b910ff226e200cd14d05b1005e1689269027e410417f4011857e058c02f8011086649a490f82d10076035c1f3814504c9004602a801700be0044098827f0469005e15f805f05260a94008867d0b9e00640b180ed002e00bc04a816f010204f413a84b90cae0bcc8919097129e032c0954081802e4102017c017002219ac02f815f004609948c3802f0341005e008866b00be005c93c815f004606e40d38365069620fc017401780be004433582bf028a050c0468017034e10e412d80c0802f0d8c15c4011802e053c02f80110b9a157c2ab855d0046051413d81430a56117c6a28d930492007c04d89e902a5005e0a7805f002217342af85570aba008c0a2827b002e058c00c83af044618247eb889a8023017c0a782bf05260a940b186b90246038c0408699017602d4008908508fa0bcc0a1834b0462057a008c0ed0c7e017c05a800d0022003c2e381630af614f482785f10bfe18ac1a582af022a062205dc05f057e0a4c15280e30cda02ec29e84391712030205dc05f057e0a4c15280e30cda03b4842847708fa2ae421c8107025d020602f814f057e0a4c15281630d72048c071866d01da020493880df056e04e42ff888902b62ae409b8849025e02ea0adc05f057e12e41ec90850da215d401141378246017c05a814f057e0a4c15281630d72038c93882b70bfe222415d866d09860bcc0d0803f08da15dc0af4123829e0afc02f8293054a058c35c8fff03f5041e00a888902462122060c07d02c60afc097802108f20d940ad80d7230e008a03ec293029a3fba02fc037005a00642dd804f82c21d743b18fbb0e0204da026c037082a00b200cc02d00320c14076814f0b7601344c8899f041a4502026c01901da053c2dd82d7131a081c01b401981da053c4c68307060a03b42dd8019119a0b5c46587070ac6268c0838767117d00661838293009e058c15f83090aae0c2c03e826106c60d9431090d500be11ec02684c30f260062026c13f01da0efc1ee9055025e01345d3818d0329017e0b18309009e0c1c2ab830b00fa18841b2826105260c1407685bb057e1c540a3805f09860efc1de83dd20aa174c369817b130a0a444e0405f80be405a03ec293057e11dc1d8807d07b20fac1a5811f0182130a185c2bf0286117423c4309860e0afc027830501da26f433683090c821b42184c2bf00460fac1a583e7018303045cb4307857e013c0b1803b01ae04f40ad826507ce008a0adc2bf1f921b4209ec2fb0286057a06bc2bf051209cc09e404f809e035c02a404f81da10cc4d18305029e16ec0ad89bd05ae26341838207009e2672103c0ab040d013e2b18885009e03fc3bf897c860f232c2b1804f01fe1dfc45f42078a6e176c37e82071195056e2eb82d71379035e21c84b902c603b42dd830708d60d8c0d3815b08ba0e7c06b82f30a4a26fa0adc14f01a6058c21c81a70d722224235846d01da16ec0a380ff0612035c0ad81fa8247048c06f43098ac626fa183c30501da0c0c4de4305829e03b44c6802d060a0bdc07689bb160e00dc2e7896900aa3eb493484d31345) (ReplayFast.packedGroup 6 0xcc0a780010e3a06b412382490456026c07b8581001e06c402b400f829e000438e81430145002e01681ad000a00cc007800101da3f14005805f010e04ac07b803f01ce1bdc035400b854206b4019800f01da3f140a280612256002c08e805b052a035a02dc14f01962632019c15f05560872002c583208200cc1a4800505560a4c0d983bd00d20fca019c583208200140d680330556008c0008db2806715d41ce82c5058e0ef443490d4800b00cc0478005029e02ec0d6824900b500ce0a79041073a15d400282ab052600cc0d98fa100d300448794033855616542ab839d04221e1c16781ad21e6302c12480330d7219044904033856249f486f80ed02f1001682082ab052606b405a80b3000a00cc2ba888905de1e1c7d082cf098212fc43481b301e243cc0378c0b1a4204b403486b8806702ec0028033208100160d6800520820e7414982ab016a02cc1a483db21e60afc93c8365023e0a9a04dc29303662224563408f835a410404782ab052615d41ce855b03660ef47d0818505e5023e82082ab011e0e7c05e408fa0820aac009802280fb06cc44f819680b7016c00f81af0362353a02dc01f14aa3522029c3b100b500ce15580228013050c0a2809b011e014c208803300fa02f4002814f00021c7438880d102960304061838b0011030e09a81c501c1030604d808f00a6104401980bd000a053c0a1800101821c7204dc053006600040e880fd06d63c6203ec0ed029e000438e802d13b60b4c4af80eb1f85014e0298033028a01f404d83a3029e050c000871d0392050c0a28053006601f404d83a3029e000438e8711018a08a4060cf1908c639ea03ec053029e0ea41cf81430002075c38e40538066053c000871d00a631a403e8f1908c6050c73d407d800231a40e982a11e39014e0a780010e3a00cc78f81d31e2e3bc40a18f2308ca08ea019c14f018600cc22f87ad028603440298a2b042d00ce22f87ad075a00cc0a181d68067050c1d580c1075a023c22f87ad028a034401985950aae06ac0df82b5009a1e1c03e80c8806703140eb80d10ae603ec2cf8647009a11241e28293059e0bb425983ef030a007c01981e8818b3c3c2318e748187000438e40c1828a38940a78149074a0514000871d02861c4205ec023075e02ee00090f281373c4478f8f05045238a201ac09b02220afc01a40b785a621e492e89bc81630eb46ac40ad84e604040b3409f8a5e14d204dc2bf04420d4c01ac035021d02560d682a10579010e17782cf008615d48c5916500cd024e1f3835c81170b4c67d408782d2074407e8d9e80e7021c0d2402185360fa200ec2e10196134433382fd0f9a3ee439f87050bc6177c7f187c90d9219dc30082248033053c12b81ed0286000438e81c70b02051400c80870039006672f827b00310076039829305c6051401080ed007e0d4414180cf036649b400e80611091007605b9125003a06742f9402180e600fc8c383eb0aba021c0d9808b019e16cc84d80610041022e07680df033a3faa043c435013d01ce06c8ec70e5e05140f3801980e600640a940819d5a078475a4019803217da03dc571208d01e615f82a480cf0afc08b83bd03e201e40d9402788e2009c0334077853a416a033c57f22a6019c827800d0115019e0bf8db680cb01940ee81d51ef501966b381d11ad5014e29580790511002e029800a80c7016c0a18043059e018c2b98fed039601ea031c14f00c6072c3d0406385260a9415f805d81a21c72021c05b0006016c0628043039616940a1865b03da071a021c05b018a010c2d281430cb60342021c0431456050c068405b845e091202cc14f0e39015e0a1812880a7014c0e68f3080a70d7c0e780ba806b0afc097846f00f9002e0058f3a8063205c52c401980ce07ba005c2011e59000606080030286001417f805507520a143158011001600040188193028a451c13d80191dce3874775865904f9006600c8e491efa099c01a40198cb204d40d88e4b04d22752005cbe50cfe02cc0f940018062050c0608003000a0bec25e847d05fe064c142803f028a117c1c58061012200848a3809304f6002c32c856903ea1db481782090002016c02981351cde151400c40539c1202c470a400b88be002c72c8e210cae09a4569400b801639ac77e805b01ea195c032400b84ce002c75880358cae112c561400b80b603d40054031828603040018005050a0154315809305f612f417f819308fa0cec0a2845f0062086c71a8e8b071603d402d8ed900171d3c0b98033001500c60a180c10006001417d84bd08fa0bfc0a280311c620e2c76a914704f63cf4329844b04da2b0a018c1430182000c002805507520044142862b05f612f425c84a908fa0bfc0a2845f0ad200c40438541006a3d1c7468e3b183a016c3da40358ad208fc02d80191c1900c62c082bf08be0d240b8801d1bae39cc785805b047d00662258653048207f2002c03f00c60e7c048400380aa001403180c102860514076845f074a02341d18011000600c400c8e331c6e0f2401a8dad00a6016404d81e31c6a151c1e481ff1c36304c3a587a7220a3a6471c40539af6039c016403580ba0b1c01b4031800600141d18011074a03b40188de700ba0b1c07780368063000c00283a51e62051471781431d0a03d422f805700ca194c13c400388be05140a18005074a)))) (q (q (ReplayFast.packedGroup 6 0x5b4018401b8316054c87d80c70df1006615f871d09620b4c00c81530336062c1268b6680330afc38e82fd0f1e097c3438031102e056200ac4a3006d004e13b810a800b001401b400f8542050c001400985560022006c2db1379001e169800680070034007800304ae0052001c00d08ba004c007800d0006016400c81c301610066007821908c2094a009c00f001a004c02f8003028a034c17c80591de2198c0ec81db16cd004e006845d001e0034001805906f2079c14980630b620a92007c00d001e004c0a2801901a60004113805905260a9463482b508c6006c12980730325006e7bd80fd1f01004e0068013035a01848954013801a3b74006800118d2189414e80a7028a00fc007879508c63bb47268103050100360068065047a008c0098f8b03ba35b2009c1b701fa35aa006c00d002603cc00d81410076009a00dcbcf036e3442009c00d001e004c232812700b1004e6b881b71f310036006835f02ca003c231805905fe08e2006c00f002600340b2804900963934776801f029e1c74129801b1ab1007e007847d0306006e0d681031f090036009800d20c5004e1278e2d0ab20b2429383e100260bfc05382531ab2070478e40138a4e38b41ea916d007645448c58259182200b2007cc5318a2003c75680130556007c75a801b1d4a15d4831802f08ba462c0068d41057e019c83b811b1c5a3a6a00dc00f1d5a004c155801b03aa350200dc35f003e3ad40078ead029e006c2008e82803f003c7568013055608040e981b71d363a946a080010409004e0108e170026350400f8eb5001e3ab401283a91d3608a47484021802605146a04013803e3ad40078ead00e2004c7528ebd0ca600843678e708043007c75a800f1d5a01c40098ebd1d4a00a401087968053007c75a800f1d5a01c4009816b059611043ce9057010a3a42012c01f1d6a08040e981b71d363a941288d40803f003c756801f075a109a00fcd41001e3ab4213800f1d5a0e9c74d8ebd0376195c748401b9d4a3afc23e84610e39003e026800f00360744752401b8036003c00f8e9b0822008e815918b001a0b7c716401b801e03f475a400f8526007c74d8411001e0bb415a82ad004a006c0118d41040a3a941fe8dc91f8a250c2308ebf07f63aec014926d0f7d00a62bc90468047003c012841100e243cc0af401b882200a475d80231a82006c0af4023803e3a6c1028ea500464854741402987fe3724741822b01bd009600f8e9b073a3a9401282ed056a17cc1168e82803f0524014804d001e007c19d841105da014c16782b5058601ec6e483ff1d7500a6026801f067610441d282ed059e3a9415a807b004b0fec75d402387fa372200fc4110102013419d82ed01ba0eba00dc0e9008a3722009cd41036e0a741cd8e9b21e6117c00d8d81002605dc70b401ba1e6314c628801f1d7e416c22f8d4107363a6c01582ab003602840108dc901ca01fc3709057004a07d2009c01321e635040db82ab003e3afc0208c5118a602e404e80768027350401085851d5a067c0118e9101ba004c1768e7121a2372475e80e900a200a2012c6591d21007e1d183a11d6a350400f8021836a3a4200fc3a11d6a19341cd8e9b0ace151c913879d20ae43cc22f81f4803746dc04c8eb8801f0afc176400b86aa0c02004c005035a027c0af85d121e5001e1708b0a800b0014005800f0556001c1d780530296228a003c00f0556002c00281ad00961d545f2801b0272007c0af808902960ecc0d68be50eaa0ba4010800720c20022010c14f035a091c004401f801e0aac0058561035a2f9400f85770135007e007800b035a2f943aa804b0ac20aac0028caf03ee007c004815f00420aec4f380248043003c1558005035a002c2b08caf003e00240af804b004200962f9857700f9008615a82e51a75007e00581ad17ca1d54003810a8037002c0d68be50eaa03b4003907301f2037a007c00b000a003c00d8edd00a5006e007800b000a06b42b0804b17ca39a400f80210466169400d4021835a1d545f282e91cbe044c025814f0d72456c00c8147058224940af401f9cbe06b43aa829311720a92007c00b035a003c3aa8e5f0c2a2f9200dcedd0439003e00580051dba0a840b2400b835a002c00780610aee04cc00d85a50b423fb414382a10085006e007800b01da06b403081330aee05140a782ab011a006c00f8249111221243c381e4803f0024007401b807a3f12007c00b029e0014149800f0066006c03c871d004221a401281ad051600e400f81c9035e352c2318d3e804b002c0198005001e006c0108869029e0a4c03c871d035a00e4121401b800a002c007801b0043014c2ac81ad20cd006e0029147029e1c7400781ad001600cc4348039000a014c2ac828f0696164c07d80570036063c012811f01a2049421f802080af053c0d6807522c6017200dc1ad0072227c11b800500a6156408f80fb067a455c008829b012610fc00d80be8073053c1238249045a227a019c00b000a003c0298559035a126a007c00b035a0aac04a85a480170014005800f02be0f8c0b5400f8286053c000871d001600e400281ad01da49b4030809105560ebc07b834907d6003c094858124860cf40d991571d320022007c061029e000438e8005035a06c400480a304923a642c088208017001401980090016001415583af0692) (ReplayFast.packedGroup 5 0xc60168003002e07ac57a4027802613ec01e8031053e1dac3858026805f005c016c647000703b40014019804a4034016400f89ae0034333802f0df21bf439a8761085e0f4419d8018800b0a841558293000a02b400740418cda19ac35c4015802a0bb2016c161005900fe138802c807b200c01640398e7e00b201ac7cd005900ce8a0802c80631034016402f915600b2014cbbf0059009e6d3802c804b1c3c016401fa37600b200dc01508f5004e065802c801b02ac016400b802a1a7a002c0150549000e0128027005a0414005825f005a000c08289690016472439e8fe3192e00144dd400b85ee0032002c02d000604144b4800b003626f48d289a2800700b400282f504be001400982a10006046417a80ae8027004c016829305c600a2009c02d05ea097a002c00d000a004c17389ba802727bc4ba801f05ee09545dc8096800b00b417b82a9137627bc4ba801302a62b444d1819d0c522c1c002895e804f00941698026804b053c5848025005a00dc4c682db161a0bf439f8271000e062c0a94025805a2c2402d802505b62c32012c02d10ca26343e68fb918521c142ef85e31fc61f240128b0b03160bac00d81530152055c57a401d809e00b2005c01502420aa414c819100060074005814302c900ae00b80350542000a012c02d0bea17e4012402985ea369c7dd873b016d009e0168fd71371003e007801d80061c540368c6502cd003e007821c80070054176800280370054149808302ea006c15481210566170c33283d7003a15cc0b8402591560892011c2ab0e0d00860c381de803b0aa432f401b85521c8a00cc04708a500560a7801b05a6005400c82bf0e3a0ab415a89b9049a26f200dc2ad0032263200ac02d055a00644c682b5137a0bdc00a89bb09b23eb44b489ef12ea12dc25a84a709621cdc0a98ad1134618cc4024015855a0064154818b02a6006c87d8833002a268a00dc019055a263415a8fe30045006600d82b50032057415f871d055a098c6708fbb0e763ee405b81548037006400d82ad056a057427480cd1729006e15a8b0c80330afc15a80190e3a00b40458b0c803300b415f871d05fa0ab425384b10032016c6d3883718521c14584861900362bd431981a30cbd006e15f871d055a016c41b8b09003a006c585401980420a6c00c40238e7a02da010c02105fa032c6d38fbb0e763e0c27484a709622da48bd856f033a03540a94021857e1c7417e866909d210c40658da7102e3ee461487050e16178c30e8fe3099e008452d90fb003d00863e482d509a220740fc86c90c160a3200fc01302a5006615f871d0032007c3799194803f0afc38e801b105a)) (q (ReplayFast.packedGroup 4 0x44155800705ee2764006801105561cf47f18013806600da003c14f000226444cf8007016d004600089bd0006053c00a861b00aa1c72006c001029e2634016814f0002004c38e80171346007417b801f0022003401b4011805a053c000801d05ee004c38e80171346004400480150c32007c05282dd03e60fc400d834b025d007e16984d3067100760a7802d00060004009871d132202dc00b80110e7a268c7f187c921f643bc4c2817d1385004e00180150c36004a00ac001029e263400a8001137a080c05b401585ee004e00089bc801700b400089bd002e0b5c4d189bb15a204ea004c003001200bc01d40098006000407681eb1345001e39e8fe300650006082814f0002013401b801d004e16ec2ee8007003a16ec1dd84fb00122bd40078b0b24f60ac40a98b0d05fa00fa004c00d09ae0eec27d8035004a00a4151844908862e8a000c02d0062053c00a82ab0026010402c802b0002004457a800909a600d44ed801f21f6002c5128153014a008201ac0030df21c047dd87d3006a43bc58682b11615002e00f834502a228940a980ff1901001e0058039059a1a0c003400b85e20bf40058b0c8027000c0098015106e2c341588b0b0046121c57a40318006053c018803b83b60162018c02d007600c4213803d00562bd201ec1eb0005) (q (ReplayFast.packedGroup 2 0x44c6800700060ac400282d3006e00642dd83008007000400180050012002c4d190ef0fa21b5c009400b829e002400280070016251438e400b809a00dc1dd84f3001d002600089ba800b053c0018001000e001415582d70d16002c4dd871d0046121c4d14005805a001c0028008800f053c000898d001a) (ReplayFast.packedGroup 0 0xed029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31906 : (runProg 6 (evenMask 217) (s31906,get4 s31906 0) p31906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h91 h92 h103 h108 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s31906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4033 u56 56) u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1134,(R (R Z5414 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u39 Z1989 39),Z6132,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2952,Z7146,Z2952,Z2952⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4605 u56 56) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u91 (R u83 Z1400 83) 91),Z5554,(R u91 (R u83 Z1400 83) 91),(R u91 (R u83 Z1400 83) 91)⟩,⟨Z2241,(R (R Z6450 u24 24) u92 92),Z2241,Z2241⟩,⟨(R Z3205 u122 122),(R Z7341 u24 24),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4828 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1581 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),(R Z6620 u122 122),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R (R Z7633 u24 24) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z906,Z5242,Z906,Z906⟩,⟨(R u44 Z1826 44),Z5861,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z6931 u64 64),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3756,(R Z7786 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4231,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1172 u24 24),Z5458,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,Z6196,Z2045,Z2045⟩,⟨(R Z3022 u27 27),Z7209,(R Z3022 u27 27),(R Z3022 u27 27)⟩⟩,⟨⟨(R u65 Z233 65),Z4687,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1470 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R (R Z6484 u24 24) u122 122),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,Z7366,Z3263,Z3263⟩⟩,⟨⟨(R Z538 u27 27),(R Z4859 u72 72),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u80 Z1642 80),Z5771,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2492 49),Z6684,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,(R Z7662 u24 24),Z3536,Z3536⟩⟩,⟨⟨(R u91 (R u83 Z970 83) 91),Z5292,(R u91 (R u83 Z970 83) 91),(R u91 (R u83 Z970 83) 91)⟩,⟨Z1850,Z5968,Z1850,Z1850⟩,⟨(R Z2677 u120 120),Z7010,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4335,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1238,Z5480,Z1238,Z1238⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨(R u91 Z3044 91),Z7251,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4774 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1494 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R (R Z6524 u92 92) u122 122),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R (R Z7501 u24 24) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z593 76),(R Z4888 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1735,(R (R Z5803 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2522,(R Z6778 u64 64),Z2522,Z2522⟩,⟨Z3618,(R (R Z7704 u64 64) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u83 Z1022 83),Z5311,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u109 Z1917 109),Z6012,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u56 56),Z7063,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4519,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1310,Z5508,Z1310,Z1310⟩,⟨(R u44 Z2197 44),Z6366,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z7308 u24 24),(R (R (R Z3102 u92 92) u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4804 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5713 u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2360 109),Z6570,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3355,Z7525,Z3355,Z3355⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5207,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1789,(R (R Z5843 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6847 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,Z7742,Z3675,Z3675⟩⟩,⟨⟨(R Z1091 u81 81),Z5376,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1962,Z6070,Z1962,Z1962⟩,⟨Z2802,(R Z7112 u24 24),Z2802,Z2802⟩,(R Z3983 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4043 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1140,Z5432,Z1140,Z1140⟩,⟨(R u39 Z1998 39),Z6150,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2962,Z7174,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z176 76),Z4615,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u91 (R u83 Z1404 83) 91),(R (R Z5568 u56 56) u120 120),(R u91 (R u83 Z1404 83) 91),(R u91 (R u83 Z1404 83) 91)⟩,⟨(R u44 Z2247 44),(R Z6456 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3209 u122 122),(R Z7345 u92 92),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4834 u56 56) u72 72) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5747 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2424 109),Z6656,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3465,(R (R Z7638 u24 24) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z921,Z5259,Z921,Z921⟩,⟨Z1830,Z5866,Z1830,Z1830⟩,⟨(R Z2650 u56 56),Z6951,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3762,(R Z7805 u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4240 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1179 83),Z5462,(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6214,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u91 Z3029 91),(R Z7230 u24 24),(R u91 Z3029 91),(R u91 Z3029 91)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4696 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1477 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3296,Z7373,Z3296,Z3296⟩⟩,⟨⟨(R u76 Z543 76),(R Z4865 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1654 u92 92),Z5777,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2505 49),(R Z6700 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R Z7680 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R u91 (R u83 Z980 83) 91),Z5298,(R u91 (R u83 Z980 83) 91),(R u91 (R u83 Z980 83) 91)⟩,⟨Z1857,(R Z5984 u24 24),Z1857,Z1857⟩,⟨Z2681,Z7037,Z2681,Z2681⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4387,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5492,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2151 44),Z6274,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3055 44),Z7259,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z308,(R Z4781 u72 72),Z308,Z308⟩,⟨(R u93 Z1498 93),Z5642,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6536,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,(R Z7506 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4895 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1750,Z5808,Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3633,(R (R Z7711 u64 64) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z1031,(R (R Z5323 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1936,(R Z6020 u122 122),Z1936,Z1936⟩,⟨Z2777,(R Z7067 u64 64),Z2777,Z2777⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4540 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z5519,Z1322,Z1322⟩,⟨Z2209,Z6372,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7312,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z360,(R Z4810 u72 72),Z360,Z360⟩,⟨(R u93 Z1531 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6582,Z2382,Z2382⟩,⟨Z3393,Z7535,Z3393,Z3393⟩⟩,⟨⟨Z776,(R (R Z5218 u56 56) u120 120),Z776,Z776⟩,⟨(R Z1812 u103 103),(R (R Z5848 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6857,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3684,(R Z7756 u122 122),Z3684,Z3684⟩⟩,⟨⟨(R Z1116 u24 24),Z5385,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨Z2828,(R Z7119 u92 92),Z2828,Z2828⟩,(R Z3995 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4192,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1145,Z5437,Z1145,Z1145⟩,⟨Z2030,(R Z6166 u64 64),Z2030,Z2030⟩,⟨Z2967,Z7182,Z2967,Z2967⟩⟩,⟨⟨(R Z190 u72 72),Z4656,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1426,Z5572,Z1426,Z1426⟩,⟨(R u44 Z2254 44),(R Z6464 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3235 u64 64),(R (R Z7352 u64 64) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4849 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1595 93),Z5752,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2470 80),(R Z6670 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3493,(R Z7644 u24 24),Z3493,Z3493⟩⟩,⟨⟨Z927,Z5267,Z927,Z927⟩,⟨Z1834,(R (R Z5870 u56 56) u120 120),Z1834,Z1834⟩,⟨(R Z2654 u56 56),(R (R Z6979 u24 24) u122 122),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3767,(R Z7811 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u83 Z1186 83),Z5470,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3033,(R Z7239 u92 92),Z3033,Z3033⟩⟩,⟨⟨Z270,(R (R Z4716 u56 56) u120 120),Z270,Z270⟩,⟨(R u93 Z1486 93),Z5611,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R Z6500 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3303,(R Z7385 u122 122),Z3303,Z3303⟩⟩,⟨⟨(R u91 (R u76 Z548 76) 91),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5785 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6719 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z7691 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z1004,(R (R Z5303 u56 56) u120 120),Z1004,Z1004⟩,⟨(R Z1866 u108 108),Z5992,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),Z7048,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4407 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5499 u56 56) u120 120),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2180,(R Z6290 u64 64),Z2180,Z2180⟩,⟨(R u44 Z3062 44),Z7267,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z317,(R Z4786 u72 72),Z317,Z317⟩,⟨(R u29 Z1502 29),Z5646,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6548,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3328,(R (R Z7511 u24 24) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z4899 u56 56) u72 72) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1755,(R (R Z5812 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R Z6828 u24 24) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3641,(R Z7725 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u29 Z1044 29),Z5347,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,(R Z6028 u64 64),Z1946,Z1946⟩,⟨(R Z2781 u120 120),Z7086,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4556,Z141,Z141⟩,⟨Z1341,Z5537,Z1341,Z1341⟩,⟨Z2232,Z6384,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7319 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4817 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z6596,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3418,Z7541,Z3418,Z3418⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5229,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R Z1817 u103 103),Z5852,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6883 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3729,(R Z7768 u64 64),Z3729,Z3729⟩⟩,⟨⟨(R Z1121 u24 24),Z5401,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1973,(R Z6100 u64 64),Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7127 u64 64) u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4219,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1164,Z5442,Z1164,Z1164⟩,⟨(R u39 Z2037 39),(R Z6186 u24 24),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2999,(R Z7203 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z221 65),Z4673,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5578,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6476 u24 24),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3246,(R Z7359 u122 122),Z3246,Z3246⟩⟩,⟨⟨Z512,(R (R (R Z4855 u56 56) u72 72) u120 120),Z512,Z512⟩,⟨(R (R Z1629 u16 16) u64 64),Z5758,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2477 80),(R Z6678 u122 122),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3525,(R Z7654 u24 24),Z3525,Z3525⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5281 u56 56) u120 120),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u44 Z1838 44),Z5956,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2670,(R Z6987 u92 92),Z2670,Z2670⟩,⟨Z3793,(R Z7842 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4297 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,Z5476,Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R Z6250 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u91 Z3038 91),(R Z7244 u92 92),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4768 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1490 93),Z5618,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z6514 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3312 u120 120),(R Z7391 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z556,(R Z4884 u72 72),Z556,Z556⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5798 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6737 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R Z7697 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u83 Z1016 83),(R (R Z5307 u56 56) u120 120),(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z1870 u108 108),Z6000,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z7058,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5503 u56 56) u120 120),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6358 u92 92),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u44 Z3072 44),(R Z7280 u122 122),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4798 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5650,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6560 u122 122),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3339,(R Z7516 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z724,(R Z4903 u72 72),Z724,Z724⟩,⟨Z1761,Z5816,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,Z7733,Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1077 93),Z5368,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,Z6048,Z1956,Z1956⟩,⟨Z2785,(R (R Z7107 u24 24) u92 92),Z2785,Z2785⟩,Z3882⟩⟩,⟨⟨⟨Z160,Z4593,Z160,Z160⟩,⟨(R (R Z1356 u92 92) u122 122),Z5545,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R Z2237 u108 108),(R Z6392 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3182 u64 64),(R Z7335 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4823 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1567 29),Z5736,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6608,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3451,(R Z7545 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z883,Z5234,Z883,Z883⟩,⟨Z1822,Z5856,Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R Z6905 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3735,Z7774,Z3735,Z3735⟩⟩,⟨⟨Z1128,Z5409,Z1128,Z1128⟩,⟨(R u39 Z1980 39),(R Z6122 u24 24),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u49 Z2895 49),Z7137,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4023 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1135,Z5424,Z1135,Z1135⟩,⟨(R u39 Z1993 39),Z6134,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2953,(R Z7151 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4607 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u91 (R u83 Z1401 83) 91),(R (R Z5555 u56 56) u120 120),(R u91 (R u83 Z1401 83) 91),(R u91 (R u83 Z1401 83) 91)⟩,⟨(R u44 Z2243 44),(R (R Z6451 u24 24) u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3206 u122 122),(R (R Z7342 u24 24) u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4829 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1582 93),Z5744,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6624,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R (R Z7634 u24 24) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z907,(R (R Z5243 u56 56) u120 120),Z907,Z907⟩,⟨(R u44 Z1827 44),(R (R Z5863 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6947 u24 24),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3758,Z7789,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,Z4232,Z35,Z35⟩,⟨(R (R Z1173 u19 19) u24 24),Z5459,(R (R Z1173 u19 19) u24 24),(R (R Z1173 u19 19) u24 24)⟩,⟨Z2048,Z6198,Z2048,Z2048⟩,⟨(R Z3023 u27 27),(R (R Z7227 u24 24) u92 92),(R Z3023 u27 27),(R Z3023 u27 27)⟩⟩,⟨⟨Z244,Z4688,Z244,Z244⟩,⟨(R u29 Z1472 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),(R Z6486 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3291,Z7368,Z3291,Z3291⟩⟩,⟨⟨(R u76 Z539 76),(R Z4861 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u80 Z1646 80),Z5773,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2495 49),(R Z6688 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3538,(R Z7665 u24 24),Z3538,Z3538⟩⟩,⟨⟨(R u91 (R u83 Z971 83) 91),(R (R Z5294 u56 56) u120 120),(R u91 (R u83 Z971 83) 91),(R u91 (R u83 Z971 83) 91)⟩,⟨Z1851,Z5974,Z1851,Z1851⟩,⟨Z2678,(R Z7015 u64 64),Z2678,Z2678⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4336,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5489,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2140 44),Z6264,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u91 Z3045 91),Z7252,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z300,(R Z4775 u72 72),Z300,Z300⟩,⟨(R u93 Z1495 93),Z5635,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R Z6528 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z7502 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1736,Z5804,Z1736,Z1736⟩,⟨(R u49 Z2523 49),(R Z6794 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3619,(R Z7706 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u83 Z1025 83),Z5312,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R Z1920 u103 103),Z6014,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z7064,Z2768,Z2768⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4527,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1315,Z5515,Z1315,Z1315⟩,⟨(R u44 Z2198 44),Z6368,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7309 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4806 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1527 93),Z5714,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6572,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3357,(R Z7530 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z755 80),Z5209,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1799,Z5844,Z1799,Z1799⟩,⟨Z2575,Z6848,Z2575,Z2575⟩,⟨Z3679,Z7743,Z3679,Z3679⟩⟩,⟨⟨Z1095,(R (R Z5378 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1963,Z6072,Z1963,Z1963⟩,⟨(R u39 Z2804 39),(R (R Z7115 u24 24) u122 122),(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,Z5433,Z1142,Z1142⟩,⟨(R u39 Z1999 39),Z6154,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2963,(R Z7176 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u76 Z181 76),Z4616,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u91 (R u83 Z1406 83) 91),Z5569,(R u91 (R u83 Z1406 83) 91),(R u91 (R u83 Z1406 83) 91)⟩,⟨(R u44 Z2248 44),(R Z6458 u24 24),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3211,(R Z7347 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z488 76),(R Z4835 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5748 u56 56) u120 120),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2435,Z6660,Z2435,Z2435⟩,⟨Z3467,(R (R (R Z7640 u24 24) u92 92) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z922,Z5261,Z922,Z922⟩,⟨Z1831,Z5867,Z1831,Z1831⟩,⟨(R Z2651 u56 56),(R Z6958 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3763,(R Z7807 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4243,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1180 83),Z5464,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6216,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3030,(R Z7233 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R u14 Z262 14),Z4708,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5605,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2315 109),(R Z6494 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3297,Z7375,Z3297,Z3297⟩⟩,⟨⟨(R u91 (R u76 Z544 76) 91),(R Z4866 u72 72),(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5782,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6704 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,(R (R Z7687 u24 24) u64 64),Z3582,Z3582⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z5299 u56 56) u120 120),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1860,(R Z5986 u92 92),Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z7039,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4397,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5493,Z1254,Z1254⟩,⟨(R u44 Z2152 44),Z6280,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3056,(R Z7262 u122 122),Z3056,Z3056⟩⟩,⟨⟨(R u39 Z309 39),(R Z4782 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1499 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6538,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3324,(R Z7508 u24 24),Z3324,Z3324⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4896 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1751,Z5809,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R Z6820 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3635,(R (R Z7720 u92 92) u122 122),Z3635,Z3635⟩⟩,⟨⟨Z1034,Z5335,Z1034,Z1034⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨Z2778,(R Z7083 u24 24),Z2778,Z2778⟩,Z3875⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4547,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1323,Z5532,Z1323,Z1323⟩,⟨Z2229,Z6378,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7314,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z366,(R Z4811 u72 72),Z366,Z366⟩,⟨(R u93 Z1533 93),Z5722,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6584,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3395,(R Z7536 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5219,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1813 u103 103),(R (R Z5849 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),(R Z6862 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3688,(R Z7758 u64 64),Z3688,Z3688⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z5386 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,(R Z6092 u122 122),Z1969,Z1969⟩,⟨Z2831,(R Z7120 u92 92),Z2831,Z2831⟩,(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,Z5438,Z1146,Z1146⟩,⟨(R u39 Z2032 39),Z6170,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2969,Z7183,Z2969,Z2969⟩⟩,⟨⟨Z194,(R (R Z4659 u56 56) u120 120),Z194,Z194⟩,⟨Z1428,(R (R Z5573 u56 56) u120 120),Z1428,Z1428⟩,⟨(R u44 Z2256 44),(R Z6470 u24 24),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3237,Z7356,Z3237,Z3237⟩⟩,⟨⟨(R u76 Z501 76),(R Z4850 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1606,Z5754,Z1606,Z1606⟩,⟨(R u80 Z2471 80),(R Z6672 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3495,(R Z7646 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5273 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u44 Z1835 44),(R (R Z5871 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2662,(R (R Z6981 u24 24) u64 64),Z2662,Z2662⟩,⟨Z3769,Z7835,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4252,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,Z5471,Z1190,Z1190⟩,⟨(R u109 Z2110 109),Z6240,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u91 Z3034 91),(R Z7240 u92 92),(R u91 Z3034 91),(R u91 Z3034 91)⟩⟩,⟨⟨Z283,(R (R Z4719 u56 56) u120 120),Z283,Z283⟩,⟨(R u93 Z1487 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),(R Z6504 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,Z7386,Z3306,Z3306⟩⟩,⟨⟨(R u91 Z550 91),(R Z4873 u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5786,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6720 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R Z7692 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z1005,Z5304,Z1005,Z1005⟩,⟨Z1867,Z5994,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z7054,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4409,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1286 93),Z5500,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6292 u64 64),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u44 Z3066 44),(R Z7269 u122 122),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4789 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5647 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6550,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3331,(R Z7512 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z4900 u56 56) u72 72) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1756,(R (R Z5813 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6829 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3642,(R (R Z7726 u64 64) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z1065,(R (R Z5348 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1948,Z6030,Z1948,Z1948⟩,⟨(R Z2782 u120 120),Z7087,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨Z147,Z4561,Z147,Z147⟩,⟨Z1350,(R (R Z5538 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨Z3158,(R (R Z7332 u24 24) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z406,(R Z4819 u72 72),Z406,Z406⟩,⟨(R u29 Z1555 29),Z5733,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6598 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3422,Z7542,Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5230,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R Z5853 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6887,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3730,Z7770,Z3730,Z3730⟩⟩,⟨⟨Z1122,Z5403,Z1122,Z1122⟩,⟨Z1974,Z6108,Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u120 120),Z7128,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1169 u19 19) u24 24),Z5454,(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨(R u39 Z2039 39),(R Z6187 u24 24),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3005,(R Z7204 u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4679 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1438 u12 12) u27 27),Z5579,(R (R Z1438 u12 12) u27 27),(R (R Z1438 u12 12) u27 27)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6478 u24 24),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3259,(R Z7361 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z534 u12 12),(R Z4856 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5760,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2481 80),(R Z6680 u122 122),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3527,(R Z7658 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R Z934 u81 81),Z5282,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1845,Z5958,Z1845,Z1845⟩,⟨Z2674,(R (R Z6991 u64 64) u92 92),Z2674,Z2674⟩,⟨Z3794,Z7844,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4299 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1228,(R (R Z5477 u56 56) u120 120),Z1228,Z1228⟩,⟨(R u109 Z2122 109),(R Z6252 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u91 Z3041 91),(R (R Z7245 u92 92) u122 122),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4769 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1491 93),Z5620,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z6516 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3314 u120 120),(R Z7394 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1712,Z5799,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6742,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R Z7699 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u83 Z1018 83),(R (R Z5308 u56 56) u120 120),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6006,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2734,Z7059,Z2734,Z2734⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4456 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2187 u122 122),(R Z6360 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3083,(R Z7282 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4800 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1507 29),Z5652,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),Z6564,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,(R (R Z7521 u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5194,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1762,(R (R Z5839 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z6839,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3651,Z7735,Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,(R Z6054 u24 24),Z1957,Z1957⟩,⟨(R Z2786 u120 120),(R Z7108 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4596,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5547 u56 56) u120 120),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R Z2238 u108 108),Z6394,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3183,(R Z7337 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z441 65),(R Z4824 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1568 29),Z5737,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6610,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3452,Z7552,Z3452,Z3452⟩⟩,⟨⟨Z894,Z5236,Z894,Z894⟩,⟨(R u44 Z1823 44),(R (R Z5857 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),(R Z6906 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3738,(R Z7775 u64 64),Z3738,Z3738⟩⟩,⟨⟨Z1131,Z5411,Z1131,Z1131⟩,⟨(R u39 Z1983 39),(R Z6124 u24 24),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2933 113),Z7139,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4027 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4036 u56 56) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,(R (R Z5427 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u39 Z1994 39),Z6136,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2958,(R Z7162 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4608 u56 56) u120 120),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u91 Z1402 91),Z5556,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u44 Z2244 44),(R (R Z6452 u24 24) u92 92),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3207 u122 122),(R Z7343 u92 92),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4831 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1583 93),Z5745,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R Z6628 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R (R Z7635 u24 24) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z908,Z5246,Z908,Z908⟩,⟨Z1828,(R (R Z5864 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2628,(R Z6948 u92 92),Z2628,Z2628⟩,⟨Z3759,(R (R Z7795 u64 64) u122 122),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1175 83),(R (R Z5460 u56 56) u120 120),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z2067,Z6210,Z2067,Z2067⟩,⟨Z3026,(R Z7228 u24 24),Z3026,Z3026⟩⟩,⟨⟨Z247,(R (R Z4693 u56 56) u120 120),Z247,Z247⟩,⟨(R u29 Z1474 29),Z5586,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6488 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3293,(R Z7369 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u91 (R u76 Z541 76) 91),(R Z4862 u72 72),(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,⟨(R u80 Z1648 80),(R (R Z5775 u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2496 49),(R Z6692 u122 122),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3540,(R (R Z7666 u24 24) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u83 Z972 83),Z5295,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1854,Z5976,Z1854,Z1854⟩,⟨(R Z2679 u120 120),(R Z7024 u122 122),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4343,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5490 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨Z3046,Z7253,Z3046,Z3046⟩⟩,⟨⟨Z302,(R Z4777 u72 72),Z302,Z302⟩,⟨(R u93 Z1496 93),Z5638,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R (R Z6532 u64 64) u92 92),Z2329,Z2329⟩,⟨Z3319,(R Z7503 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4891 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1737,Z5806,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6798,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,(R Z7707 u92 92),Z3620,Z3620⟩⟩,⟨⟨Z1027,Z5318,Z1027,Z1027⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨Z2769,(R Z7065 u122 122),Z2769,Z2769⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4537 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,Z5516,Z1317,Z1317⟩,⟨(R u44 Z2199 44),Z6370,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u122 122),Z7310,(R (R (R Z3104 u92 92) u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z354,(R Z4808 u72 72),Z354,Z354⟩,⟨(R u93 Z1528 93),Z5716,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6578,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z7531,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z758 80),Z5213,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1800,Z5846,Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z6850,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3680,(R Z7745 u122 122),Z3680,Z3680⟩⟩,⟨⟨Z1105,Z5380,Z1105,Z1105⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨Z2805,(R (R Z7117 u24 24) u64 64),Z2805,Z2805⟩,(R Z3988 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4047 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1143,Z5434,Z1143,Z1143⟩,⟨(R u39 Z2001 39),Z6156,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2964,(R Z7177 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z182 76),Z4620,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R u91 Z1409 91) u92 92),Z5570,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u44 Z2250 44),(R Z6460 u24 24),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3233 u64 64),(R (R Z7350 u92 92) u122 122),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4836 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1593 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6664 u122 122),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3488,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z923,(R (R Z5264 u56 56) u120 120),Z923,Z923⟩,⟨(R u44 Z1832 44),Z5868,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2652,(R (R Z6971 u24 24) u92 92),Z2652,Z2652⟩,⟨Z3764,(R Z7809 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4244,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u83 Z1181 83),Z5466,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6224 u122 122),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3031,(R (R Z7235 u24 24) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z263,(R (R Z4711 u56 56) u120 120),Z263,Z263⟩,⟨(R u93 Z1484 93),Z5606,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R Z6496 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3300,(R Z7376 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u76 Z545 76),(R Z4867 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5783 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6708 u64 64) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3585,(R Z7688 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z989,Z5300,Z989,Z989⟩,⟨Z1863,(R Z5988 u92 92),Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R Z7042 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3830⟩⟩,⟨⟨⟨Z87,Z4404,Z87,Z87⟩,⟨(R u29 Z1260 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,(R Z6284 u122 122),Z2156,Z2156⟩,⟨(R u44 Z3060 44),(R Z7264 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4783 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1500,Z5644,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6540,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3325,(R (R Z7509 u24 24) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4897 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1752,Z5810,Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R Z6821 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3637,(R Z7721 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R Z1041 u92 92),Z5342,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1940,Z6024,Z1940,Z1940⟩,⟨Z2779,(R Z7084 u92 92),Z2779,Z2779⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4551,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,Z5533,Z1327,Z1327⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7316,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4812 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1535 93),Z5723,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6588,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3413,(R Z7538 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5220,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1814 u103 103),Z5850,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6873 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3725,(R Z7760 u122 122),Z3725,Z3725⟩⟩,⟨⟨(R Z1118 u24 24),Z5397,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1971,Z6096,Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7122 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4007 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4203,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1147,(R (R Z5439 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u39 Z2034 39),Z6178,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2970,(R Z7185 u122 122),Z2970,Z2970⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4660 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1431,Z5576,Z1431,Z1431⟩,⟨(R u44 Z2259 44),(R Z6472 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3242,Z7357,Z3242,Z3242⟩⟩,⟨⟨Z505,(R Z4852 u72 72),Z505,Z505⟩,⟨(R (R Z1627 u16 16) u24 24),Z5755,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2475,Z6674,Z2475,Z2475⟩,⟨Z3496,(R Z7648 u24 24),Z3496,Z3496⟩⟩,⟨⟨(R Z931 u81 81),Z5279,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u44 Z1836 44),(R Z5907 u24 24),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,(R Z6982 u92 92),Z2668,Z2668⟩,⟨Z3773,(R Z7840 u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4289,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1191 83),Z5472,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u109 Z2115 109),(R Z6246 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u91 Z3035 91),(R Z7242 u92 92),(R u91 Z3035 91),(R u91 Z3035 91)⟩⟩,⟨⟨Z292,(R (R Z4720 u56 56) u120 120),Z292,Z292⟩,⟨(R u93 Z1488 93),Z5614,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R Z6510 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3309,(R Z7387 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z551,(R Z4874 u72 72),Z551,Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5788,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z6734,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3594,(R (R Z7694 u92 92) u122 122),Z3594,Z3594⟩⟩,⟨⟨Z1009,Z5305,Z1009,Z1009⟩,⟨(R Z1868 u108 108),Z5996,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7056 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4420,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),Z5501,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),(R Z6354 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3067,(R Z7271 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z340,(R Z4794 u72 72),Z340,Z340⟩,⟨(R u29 Z1504 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6552,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,(R Z7513 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4901 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1759,Z5814,Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R Z6830 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3644,(R (R Z7730 u92 92) u122 122),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1070 93),Z5349,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,Z6032,Z1951,Z1951⟩,⟨(R Z2783 u120 120),Z7089,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨Z148,(R (R Z4576 u56 56) u120 120),Z148,Z148⟩,⟨(R Z1354 u92 92),Z5539,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,Z6388,Z2235,Z2235⟩,⟨Z3175,(R Z7333 u24 24),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z408 1),(R Z4821 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R Z6600 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3427,(R Z7543 u122 122),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5231 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1820 44),Z5854,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),(R Z6889 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3732,Z7771,Z3732,Z3732⟩⟩,⟨⟨Z1124,(R (R Z5404 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u120 120),Z7131,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4015 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4227,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1170 u19 19) u24 24),Z5455,(R (R Z1170 u19 19) u24 24),(R (R Z1170 u19 19) u24 24)⟩,⟨Z2041,(R Z6190 u92 92),Z2041,Z2041⟩,⟨Z3011,Z7206,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4680 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1439 u12 12),Z5580,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6480 u24 24),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3260,Z7362,Z3260,Z3260⟩⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z4857 u72 72),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5768,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u108 108),Z6682,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3528,(R (R Z7659 u24 24) u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u91 (R u83 Z967 83) 91),Z5283,(R u91 (R u83 Z967 83) 91),(R u91 (R u83 Z967 83) 91)⟩,⟨Z1847,Z5960,Z1847,Z1847⟩,⟨(R Z2675 u120 120),Z7001,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3797,(R Z7846 u122 122),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4300 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1229,Z5478,Z1229,Z1229⟩,⟨(R u109 Z2128 109),Z6254,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,(R (R Z7247 u64 64) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4770 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z6518 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3315 u120 120),(R (R Z7396 u64 64) u122 122),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4886 u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1733,Z5801,Z1733,Z1733⟩,⟨(R u113 Z2518 113),(R Z6747 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R Z7702 u92 92) u122 122),Z3615,Z3615⟩⟩,⟨⟨(R u83 Z1019 83),(R (R Z5309 u56 56) u120 120),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u109 Z1905 109),Z6008,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2753,Z7060,Z2753,Z2753⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4459,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R (R Z5505 u56 56) u120 120),Z1307,Z1307⟩,⟨(R (R Z2188 u108 108) u122 122),Z6362,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3099 u108 108) u122 122),(R Z7284 u122 122),(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4802 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5710,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2357 109),(R Z6566 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,Z7522,Z3351,Z3351⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5203,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1763,Z5840,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6840,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,(R Z7738 u122 122),Z3671,Z3671⟩⟩,⟨⟨(R u93 Z1083 93),Z5373,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R Z6056 u24 24),Z1960,Z1960⟩,⟨Z2787,(R Z7109 u24 24),Z2787,Z2787⟩,Z3885⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4600,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1358 u122 122),Z5548,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R Z2239 u108 108),Z6396,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3199,(R Z7339 u24 24),Z3199,Z3199⟩⟩,⟨⟨Z455,(R Z4825 u72 72),Z455,Z455⟩,⟨(R u29 Z1569 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z6612,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,(R Z7554 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z897,Z5238,Z897,Z897⟩,⟨Z1824,(R (R Z5858 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6912,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3739,(R Z7784 u122 122),Z3739,Z3739⟩⟩,⟨⟨Z1132,(R (R Z5412 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u39 Z1984 39),(R Z6126 u92 92),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2939 113),Z7141,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4039 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1139,Z5428,Z1139,Z1139⟩,⟨(R u39 Z1996 39),Z6138,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2959,Z7165,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z175 76),Z4612,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u91 (R u83 Z1403 83) 91),Z5567,(R u91 (R u83 Z1403 83) 91),(R u91 (R u83 Z1403 83) 91)⟩,⟨(R u44 Z2245 44),(R Z6454 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3208,(R Z7344 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u14 Z478 14),(R Z4833 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5746,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2421 109),Z6654,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,(R (R Z7637 u24 24) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z920,Z5258,Z920,Z920⟩,⟨(R u44 Z1829 44),(R (R Z5865 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2649 u56 56),Z6950,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3761,(R Z7796 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4239 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1178,Z5461,Z1178,Z1178⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6212,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3028,(R Z7229 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R u14 Z249 14),(R (R Z4695 u56 56) u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1476 29),Z5601,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),(R (R Z6490 u24 24) u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3294,Z7371,Z3294,Z3294⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u80 Z1652 80),Z5776,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2498 49),Z6696,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3542,(R (R Z7679 u24 24) u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u91 (R u83 Z979 83) 91),Z5297,(R u91 (R u83 Z979 83) 91),(R u91 (R u83 Z979 83) 91)⟩,⟨Z1856,(R Z5982 u24 24),Z1856,Z1856⟩,⟨(R Z2680 u120 120),Z7029,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4356 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5491,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2150 44),Z6272,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3052,Z7257,Z3052,Z3052⟩⟩,⟨⟨Z305,(R (R (R Z4780 u56 56) u72 72) u120 120),Z305,Z305⟩,⟨(R u93 Z1497 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6534,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R Z7504 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z4894 u56 56) u72 72) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1749,(R (R Z5807 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,(R (R Z7709 u92 92) u122 122),Z3632,Z3632⟩⟩,⟨⟨Z1028,Z5320,Z1028,Z1028⟩,⟨Z1934,(R Z6018 u122 122),Z1934,Z1934⟩,⟨Z2770,Z7066,Z2770,Z2770⟩,Z3873⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z4539 u56 56) u120 120),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1321,(R (R Z5517 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2205,Z6371,Z2205,Z2205⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7311,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z357,(R (R (R Z4809 u56 56) u72 72) u120 120),Z357,Z357⟩,⟨(R u93 Z1530 93),Z5718,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2381 u78 78),Z6580,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3375,Z7533,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z759 80),Z5217,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1811,(R (R Z5847 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R Z6855 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3682,(R Z7747 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z1114,Z5383,Z1114,Z1114⟩,⟨Z1967,Z6082,Z1967,Z1967⟩,⟨(R u39 Z2807 39),(R Z7118 u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z3991 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4048 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1144,Z5436,Z1144,Z1144⟩,⟨(R u39 Z2002 39),(R Z6160 u122 122),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2965,Z7180,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z187 76),Z4652,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1424,Z5571,Z1424,Z1424⟩,⟨(R u44 Z2253 44),(R Z6462 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3234 u64 64),(R Z7351 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4837 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1594 93),Z5750,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2469,Z6668,Z2469,Z2469⟩,⟨Z3489,(R Z7643 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z926,Z5266,Z926,Z926⟩,⟨(R u44 Z1833 44),(R (R Z5869 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2653 u56 56),(R Z6974 u24 24),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3765,Z7810,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4247,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,(R (R Z5469 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2083,(R Z6232 u64 64),Z2083,Z2083⟩,⟨(R u91 Z3032 91),(R Z7238 u92 92),(R u91 Z3032 91),(R u91 Z3032 91)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4715 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1485 93),Z5610,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),(R Z6498 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3302,Z7383,Z3302,Z3302⟩⟩,⟨⟨(R u76 Z547 76),(R Z4869 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5784 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6712 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3586,(R Z7689 u92 92),Z3586,Z3586⟩⟩,⟨⟨Z1003,Z5302,Z1003,Z1003⟩,⟨(R Z1865 u108 108),Z5990,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),Z7044,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3843⟩⟩,⟨⟨⟨Z88,(R (R Z4405 u56 56) u120 120),Z88,Z88⟩,⟨(R u29 Z1261 29),Z5498,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,Z6288,Z2171,Z2171⟩,⟨Z3061,Z7266,Z3061,Z3061⟩⟩,⟨⟨Z314,(R Z4785 u72 72),Z314,Z314⟩,⟨(R u29 Z1501 29),Z5645,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6546,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3326,(R Z7510 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z4898 u56 56) u72 72) u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1753,(R (R Z5811 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z6823 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3639,(R (R Z7722 u64 64) u92 92),Z3639,Z3639⟩⟩,⟨⟨Z1042,Z5345,Z1042,Z1042⟩,⟨Z1943,(R Z6026 u64 64),Z1943,Z1943⟩,⟨Z2780,Z7085,Z2780,Z2780⟩,Z3877⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4553,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1329,Z5535,Z1329,Z1329⟩,⟨Z2231,Z6382,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7317 u122 122),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4815 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1552 u78 78),Z5724,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2385 45),(R Z6592 u122 122),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3417,Z7540,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5221,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1815,Z5851,Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6876,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3726,Z7761,Z3726,Z3726⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z5399 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1972,(R Z6098 u64 64),Z1972,Z1972⟩,⟨(R Z2835 u120 120),(R Z7124 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4009 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4215,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5441,Z1148,Z1148⟩,⟨(R u39 Z2035 39),Z6180,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2972,(R Z7187 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z200 1),Z4664,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1436 u12 12) u27 27),(R (R Z5577 u56 56) u120 120),(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R u44 Z2263 44),(R Z6474 u24 24),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3245,Z7358,Z3245,Z3245⟩⟩,⟨⟨(R Z510 u78 78),(R Z4854 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5757 u56 56) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2476 80),Z6676,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3508,(R Z7652 u24 24),Z3508,Z3508⟩⟩,⟨⟨(R Z932 u81 81),Z5280,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨Z2669,(R Z6984 u92 92),Z2669,Z2669⟩,⟨Z3774,(R (R Z7841 u64 64) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1193 83),Z5474,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u109 Z2116 109),(R Z6248 u24 24),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,(R Z7243 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4732,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1489 93),Z5616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R Z6512 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3311 u120 120),Z7390,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4875 u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5797,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6736 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,(R (R Z7696 u64 64) u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1014 u19 19) u24 24),Z5306,(R (R Z1014 u19 19) u24 24),(R (R Z1014 u19 19) u24 24)⟩,⟨(R Z1869 u108 108),Z5998,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2720 113),(R Z7057 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4444,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5502,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6356 u24 24),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u44 Z3068 44),Z7278,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z343,(R (R (R Z4795 u56 56) u72 72) u120 120),Z343,Z343⟩,⟨(R u29 Z1505 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6556,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3337,(R Z7514 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4902 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1760,Z5815,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R Z6831 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,(R (R (R Z7731 u64 64) u92 92) u122 122),Z3647,Z3647⟩⟩,⟨⟨(R u93 Z1076 93),Z5350,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1953,Z6036,Z1953,Z1953⟩,⟨(R Z2784 u120 120),Z7091,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨Z153,Z4583,Z153,Z153⟩,⟨(R (R Z1355 u92 92) u122 122),Z5541,(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R Z2236 u108 108),(R Z6390 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3181 u64 64),(R Z7334 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1557 29),Z5735,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z6606,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3430,Z7544,Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5232,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6890 u92 92),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3733,(R Z7773 u122 122),Z3733,Z3733⟩⟩,⟨⟨Z1127,(R (R Z5408 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1976,Z6116,Z1976,Z1976⟩,⟨Z2893,Z7133,Z2893,Z2893⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4228,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1171 u19 19) u24 24),Z5457,(R (R Z1171 u19 19) u24 24),(R (R Z1171 u19 19) u24 24)⟩,⟨Z2043,(R Z6192 u92 92),Z2043,Z2043⟩,⟨Z3016,Z7207,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z232 65),Z4684,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1468 29),(R (R Z5581 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z6482 u24 24) u122 122),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3261,Z7364,Z3261,Z3261⟩⟩,⟨⟨(R (R Z537 u12 12) u27 27),(R Z4858 u72 72),(R (R Z537 u12 12) u27 27),(R (R Z537 u12 12) u27 27)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5770 u56 56) u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),Z6683,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,(R Z7661 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u83 Z968 83),Z5284,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1848,Z5966,Z1848,Z1848⟩,⟨(R Z2676 u120 120),Z7003,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1232,Z5479,Z1232,Z1232⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨(R u91 Z3043 91),Z7249,(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4771 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1493 93),Z5624,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z6520 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3316 u120 120),(R Z7397 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4887 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1734,Z5802,Z1734,Z1734⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6767 u24 24),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3617,(R Z7703 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u83 Z1021 83),Z5310,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u109 Z1906 109),Z6010,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,Z7062,Z2754,Z2754⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,Z5507,Z1309,Z1309⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,⟨(R (R (R Z3101 u92 92) u108 108) u122 122),Z7285,(R (R (R Z3101 u92 92) u108 108) u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4803 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1509 29),Z5711,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),(R Z6568 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,Z7523,Z3352,Z3352⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5204 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1765,Z5842,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6842,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R Z7740 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R u93 Z1088 93),Z5375,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1961,Z6068,Z1961,Z1961⟩,⟨(R u39 Z2801 39),(R Z7110 u24 24),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3886⟩⟩,⟨⟨⟨Z164,Z4604,Z164,Z164⟩,⟨(R (R Z1359 u92 92) u122 122),Z5550,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R Z2240 u108 108),(R Z6400 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,(R (R Z7340 u24 24) u122 122),Z3200,Z3200⟩⟩,⟨⟨Z459,(R Z4827 u72 72),Z459,Z459⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5740,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2409 109),Z6616,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,Z7559,Z3456,Z3456⟩⟩,⟨⟨Z900,Z5241,Z900,Z900⟩,⟨Z1825,(R (R Z5859 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z6913,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3741,Z7785,Z3741,Z3741⟩⟩,⟨⟨Z1133,(R (R Z5413 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u39 Z1987 39),Z6130,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2942 u122 122),Z7143,(R Z2942 u122 122),(R Z2942 u122 122)⟩,(R Z4032 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31906 ok31906)
