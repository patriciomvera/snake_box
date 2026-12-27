import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 9002983966861419020308) (lf 57349)) (node (lf 1466531) (lf 6420241635954756255760) (lf 8707836088069808390212) (lf 1466531)) (node (lf 12819292319) (lf 1008901980485746734) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 138001057775664) (lf 6241755165) (lf 6241755165))) (node (node (lf 4899151881) (lf 3473749) (lf 118758396592166) (lf 4899151881)) (node (lf 95119232770189) (lf 819750793317302296) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 117661166649416) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1130533263338471512) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671497359) (lf 112155286855704) (lf 135255903092846) (lf 10671497359)) (node (lf 64325255864341) (lf 7527082315773431414812) (lf 64325255864341) (lf 64325255864341)) (node (lf 1062970472097464460) (lf 882790748511567884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648379043718709350) (lf 1153012773199069192) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 100615985488019) (lf 12885426211) (lf 108857020432432) (lf 100615985488019)) (node (lf 3825639449) (lf 1080950779504394270) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 16845832248) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 1062926485121531916) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597579) (lf 3326247) (lf 134150485868566) (lf 1597579)) (node (lf 100617059360903) (lf 98965710602256) (lf 1098997064119550032) (lf 100617059360903)) (node (lf 140750441906360) (lf 7527172400960118521908) (lf 140750441906360) (lf 140750441906360)) (node (lf 1843297) (lf 138005219033136) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 16509747248) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 12214255640) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125765) (lf 15033172052) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 140754334679156) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 918841536836894748) (lf 7305739405685070168100) (lf 44533509398543)) (node (lf 6936804533563976614036) (lf 8855337961075482624028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 140747891376140) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 8707691939896383438856) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48929945346057) (lf 112163272949836) (lf 1062977062656868400) (lf 48929945346057)) (node (lf 516147) (lf 810742496564248620) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 16375832692) (lf 53332287332425) (lf 53332287332425)) (node (lf 208914994790492) (lf 107761669537806) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 140747555078166) (lf 13221568645)) (node (lf 7046897703) (lf 112159850332176) (lf 8781713147352444665944) (lf 7046897703)) (node (lf 97926681115941660810297348) (lf 8855301946572114755638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 138001863278660) (lf 843811) (lf 843811))) (node (node (lf 112711552835723) (lf 3424633) (lf 129755526299716) (lf 112711552835723)) (node (lf 26941189365777) (lf 131948912214040) (lf 26941189365777) (lf 26941189365777)) (node (lf 7181279307) (lf 828747552714588168) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 6789077433839769534472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1153055656032239652) (lf 1543675923)) (node (lf 101717107957911) (lf 6420241643651337650206) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 1130493676355878932) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1071931485487497224) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302683) (lf 15033983072) (lf 7969885253729721565240) (lf 1302683)) (node (lf 1400987) (lf 8265060173910305767468) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 1130522264732368932) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 675621311187435540) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 101166076067876) (lf 4765048839)) (node (lf 11745468587) (lf 10469212184) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 7896125303430559924288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 140750777180230) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046286980976582788) (lf 711647910458277904) (lf 16375513168) (lf 7527046286980976582788)) (node (lf 7583703057) (lf 8855148809891132719132) (lf 7583703057) (lf 7583703057)) (node (lf 59928551661581) (lf 1130538755527983112) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 134149546344456) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980840614172431630340) (lf 11677319203) (lf 1153055656166457382) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 7379517371482252951582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 738675561106538518) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615604) (lf 9395634188) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551816850382935736334) (lf 5829873768000938803216) (lf 9076843020541638803512) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 8855256906177794457646) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1130512369261789222) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 882786895388868628) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 9003074038853966594068) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 774698306382430224) (lf 1153056757691367492) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 8855401021365870575662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832738461) (lf 138001997414448) (lf 14832738461) (lf 14832738461))) (node (node (lf 79174032212100) (lf 3424599) (lf 134151559610406) (lf 79174032212100)) (node (lf 130303739076749) (lf 963865983540641816) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 963882476215369804) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 140751985139800) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 117660831105048) (lf 6789149506826970382372) (lf 11745222795)) (node (lf 93091568025198314593222676) (lf 98966515908636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040681615) (lf 137998105182220) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 74772159791112) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532423) (lf 918844280247222307) (lf 140750776483888) (lf 118208171532423)) (node (lf 466969) (lf 117658348077086) (lf 466969) (lf 466969)) (node (lf 9076770979996205891734) (lf 16845946950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815033) (lf 828739302619283468) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1089541) (lf 3359023) (lf 738672805482364950) (lf 1089541)) (node (lf 1035927981531652258) (lf 7527136352371890192400) (lf 1099005860212703312) (lf 1035927981531652258)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 1130511270958104632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143932939) (lf 3195245) (lf 12348686392) (lf 42333143932939)) (node (lf 131403384971431) (lf 1008911876090232856) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125705) (lf 131956428636256) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 7969624018563054534664) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398537) (lf 1080971123422527516) (lf 1153029267752779812) (lf 44533509398537)) (node (lf 9002857884217955877012) (lf 8855355975473992138780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192777) (lf 137998239137806) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 7969876220142187741192) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 48932092846101) (lf 13691805772) (lf 1099008059235991600) (lf 48932092846101)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 48933972287513) (lf 2097307) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711431637323710524) (lf 130851414065166) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 9076626829067826954262) (lf 11074183301)) (node (lf 7046832165) (lf 8855401004873196158992) (lf 8781713156148537688168) (lf 7046832165)) (node (lf 125907571875973) (lf 918834385179476022) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 3219847) (lf 17181474884) (lf 95118293082253)) (node (lf 7583703087) (lf 14362001432) (lf 7583703087) (lf 7583703087)) (node (lf 15772262603) (lf 1130512367248523272) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 9076473698983914684424) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 1062940778772693030) (lf 12013707411)) (node (lf 135802505339063) (lf 8855211861385427648542) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610181) (lf 137998641790996) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1153040260990173192) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478020865789331144716) (lf 711647907975200784) (lf 1153030368606601272) (lf 10478020865789331144716)) (node (lf 1548349) (lf 1080958476085788716) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 1130533259848810532) (lf 778315) (lf 778315)) (node (lf 3350935) (lf 90169885884436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 118758262374436) (lf 11208302727)) (node (lf 15772016811) (lf 86867055984664) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 1080969471202066496) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 138004279394384) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750411) (lf 79170474893328) (lf 129756868477016) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 7527046286976412385308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947084) (lf 698139315498287116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 6789140484234552836104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 85771907383428) (lf 107214463991860) (lf 1044936275599491120) (lf 85771907383428)) (node (lf 3825655861) (lf 100066161770526) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 1044920335768289302) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443539636) (lf 9395896332) (lf 16443539636) (lf 16443539636))) (node (node (lf 105014031999119) (lf 7084252365015470014480) (lf 9076897063737167347768) (lf 105014031999119)) (node (lf 12684992669) (lf 8265006131814288850990) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 1130522264866586662) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 1062930883168043028) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 10066722838) (lf 1335429)) (node (lf 1026915284114751620) (lf 6715398548333900709904) (lf 140750776565830) (lf 1026915284114751620)) (node (lf 1441187618913452080) (lf 131953073193006) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6510338079) (lf 138003205521456) (lf 6510338079) (lf 6510338079))) (node (node (lf 109960827576454) (lf 3318163) (lf 13153894448) (lf 109960827576454)) (node (lf 1062952877763674252) (lf 819754091852234776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933166948361) (lf 117661435084876) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130534363923857512) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745353871) (lf 548888) (lf 9076545771971115532324) (lf 11745353871)) (node (lf 103916265447589) (lf 7527136358968959959068) (lf 103916265447589) (lf 103916265447589)) (node (lf 130856783528134) (lf 1130531059214909452) (lf 130856783528134) (lf 130856783528134)) (node (lf 1080995317913796782) (lf 1071931485487235080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963857191810515078) (lf 109962102210632) (lf 130849266335792) (lf 963857191810515078)) (node (lf 105565532897460) (lf 7084333445201925619756) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 16846094424) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852466233) (lf 972854491232206860) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 747680004737122326) (lf 1409392645)) (node (lf 3288653861) (lf 105562780467216) (lf 140753326932048) (lf 3288653861)) (node (lf 1728707) (lf 1008905279020630068) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 1044936279022436408) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42333143932933) (lf 3244399) (lf 130854232637496) (lf 42333143932933)) (node (lf 131403384938639) (lf 1008916274136809496) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 10402988040) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 81372987424776) (lf 7584161865) (lf 7584161865))) (node (node (lf 10035389090457605750792) (lf 774708756708950046) (lf 9076689887159191650340) (lf 10035389090457605750792)) (node (lf 65424633258023) (lf 1080949679992766492) (lf 65424633258023) (lf 65424633258023)) (node (lf 12396716473473078755400) (lf 1044920335231418382) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 891787498379329544) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988180) (lf 131954482479188) (lf 7305793459875714990136) (lf 10330573028832560988180)) (node (lf 2056381) (lf 8265006130714777223212) (lf 2056381) (lf 2056381)) (node (lf 6510288921) (lf 90170355744804) (lf 6510288921) (lf 6510288921)) (node (lf 17248813248) (lf 1044913185855242254) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 1107967979624726550) (lf 1543577607)) (node (lf 3825606665) (lf 774704900767711256) (lf 3825606665) (lf 3825606665)) (node (lf 1026930679425286276) (lf 12214501430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990887) (lf 1130537660042870852) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3441021) (lf 129755660517446) (lf 112710479093893)) (node (lf 4362477613) (lf 6346391615862070296604) (lf 4362477613) (lf 4362477613)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 9127198728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 1080958476085649452) (lf 8707691956389057855526) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7895990176750040891422) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 972862741596012564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958579) (lf 5534689831825006821388) (lf 958579) (lf 958579))) (node (node (lf 85837127663780156267462668) (lf 819734300642705424) (lf 1098979471933440056) (lf 85837127663780156267462668)) (node (lf 532541) (lf 8855446056262632734764) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 140748495478820) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 118757188632596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 134151425392676) (lf 13355835527)) (node (lf 59926672416805) (lf 10603446296) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 8855446067257749012544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 134150821412944) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879765196806) (lf 9664225296) (lf 129757942218856) (lf 9961448981879765196806)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 112713566560397) (lf 10403020812) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1153011673687425032) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 98966516703364) (lf 864791194952532022) (lf 1107986671322202160) (lf 98966516703364)) (node (lf 3825655833) (lf 8855301933377975222302) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881991) (lf 11007123492) (lf 122610110881991) (lf 122610110881991)) (node (lf 65427854778423) (lf 130851279847436) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 8707755023276515573828) (lf 999903581552459918)) (node (lf 4362592287) (lf 900815588623450158) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 1130533259983028262) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 1153022669609173012) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 10066984982) (lf 1335431)) (node (lf 3691372583) (lf 8855220860888101011472) (lf 1153049061244076102) (lf 3691372583)) (node (lf 1153027620231151800) (lf 864790090139303988) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 138004547862576) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476770955) (lf 3473761) (lf 15570108464) (lf 11476770955)) (node (lf 26941189316623) (lf 1008905279020367896) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 1008923970718318676) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 140754334580840) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 864776894858919964) (lf 1044925280483147812) (lf 26939175854093)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 130856783495310) (lf 1098963530625744908) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946225) (lf 7305739390291907379208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 1080973869248479299) (lf 1044953867785797680) (lf 13745439023113)) (node (lf 516157) (lf 8264925065921484406828) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 15838961772) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338057388088) (lf 90169483231246) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1062931982679670806) (lf 4630814725)) (node (lf 3825606695) (lf 109960827043856) (lf 8781695132953935151192) (lf 3825606695)) (node (lf 46734412128261) (lf 123157382692916) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589668568) (lf 140749837656120) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 95117487743115) (lf 3482023) (lf 108864805060676) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 963882476215304216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1044945627757707400) (lf 747682759421771784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 7969660047360073564168) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724123619464) (lf 1080950779504255006) (lf 8707908128071660404772) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 117658213859356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716473473078722576) (lf 1098963530759962638) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140753663541484) (lf 1153030365385375752) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 237595) (lf 1597524) (lf 8707746009480191049784) (lf 237595)) (node (lf 2056383) (lf 900814489111822380) (lf 2056383) (lf 2056383)) (node (lf 15034163414) (lf 882795697320525860) (lf 15034163414) (lf 15034163414)) (node (lf 3162371) (lf 1153029266276384782) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 1153049058022850582) (lf 2617368583)) (node (lf 10920724719606016802824) (lf 918820090991050776) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 12027736550504451858498) (lf 123157516910646) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 138001997496390) (lf 1925315) (lf 1925315))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 14496235600) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 7526983236581629083676) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928551710733) (lf 1071941932593037320) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 9127460872) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 140748629082150) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 810734799982854174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 1130537656821645332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 675616913140924428) (lf 7852433461) (lf 7852433461))) (node (node (lf 990895282651873428) (lf 963849490866044944) (lf 9076770962947600744504) (lf 990895282651873428)) (node (lf 4094009373) (lf 98967723868206) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 1130504672680280102) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 17181081620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3244369) (lf 101166210285606) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 94563637493784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 8855355999663247949896) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 17181139024) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 98966985670680) (lf 17181769832) (lf 87420906365063)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 1130494775330652172) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 7969741112153366380552) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47832447000599) (lf 13087719478) (lf 972885277557686320) (lf 47832447000599)) (node (lf 35737953542169) (lf 7896125284738862252062) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 393243) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259766) (lf 6789140486433576091660) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 417827) (lf 7526983229984559317008) (lf 1062957271447371844) (lf 417827)) (node (lf 12953575607) (lf 8265060175009817395246) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1130537658029604902) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 1044916484390387732) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 1153040261795479572) (lf 90117)) (node (lf 1351717) (lf 6641602564839673528336) (lf 1153040265016705092) (lf 1351717)) (node (lf 12819226783) (lf 1080959575597416494) (lf 12819226783) (lf 12819226783)) (node (lf 761885) (lf 107762541953072) (lf 761885) (lf 761885))) (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 127554489745446) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 864786790262095896) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 8855446071655795523656) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1130534362850115672) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745239183) (lf 10939432984) (lf 135256305746036) (lf 11745239183)) (node (lf 64324987297813) (lf 810733700471226396) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 828737101985349640) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171532435) (lf 12886237248) (lf 972886377069330480) (lf 118208171532435)) (node (lf 4362543129) (lf 10603888670) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571270) (lf 13154607172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913369) (lf 1098955282677366796) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1335443) (lf 3457321) (lf 135249997512726) (lf 1335443)) (node (lf 127005875364007) (lf 7084369458605781860368) (lf 140751984590928) (lf 127005875364007)) (node (lf 565315) (lf 900818887158333492) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 17181138992) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3195235) (lf 2097200) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 918839882200645656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 16107044948) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 5460866824533992112136) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 85767544659996) (lf 8707691955289546227748) (lf 26939175837705)) (node (lf 9002857885867424759972) (lf 109961632350236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 10403037198) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 9076626821371245559816) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48932092846103) (lf 1080976068271767619) (lf 1071984262045827120) (lf 48932092846103)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 6510288981) (lf 16846323828) (lf 6510288981) (lf 6510288981)) (node (lf 208914994790460) (lf 9530114062) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 7305739397988488773654) (lf 10000375941)) (node (lf 7046750217) (lf 1008885487811330064) (lf 1153051261475323992) (lf 7046750217)) (node (lf 97926681115943859833552900) (lf 105565330604086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 972885282054144068) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720901) (lf 3449251) (lf 130855037943876) (lf 86321394720901)) (node (lf 62125695688749) (lf 688152) (lf 62125695688749) (lf 62125695688749)) (node (lf 5167996939) (lf 1130504670667014152) (lf 5167996939) (lf 5167996939)) (node (lf 131957033582792) (lf 675614716265152520) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3422724115) (lf 878297596391964716) (lf 828753594659766310) (lf 3422724115)) (node (lf 135802102669491) (lf 7084324430306089467934) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 747682760227078164) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 140746615816200) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 16107044931) (lf 8707755016679445807160) (lf 1269907)) (node (lf 2056363) (lf 8855355984270085161004) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 1044925283906158628) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 6789077440436839301140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79187223900077411688054791) (lf 3342663) (lf 107763145932836) (lf 79187223900077411688054791)) (node (lf 11611234443) (lf 783713199668314136) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 8265060184905422045248) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 140754334302278) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 783715955024183312) (lf 16509747280) (lf 1171471)) (node (lf 62126769446929) (lf 86871887822876) (lf 62126769446929) (lf 62126769446929)) (node (lf 100344827939109294114947140) (lf 140747891343368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 135249057988616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 11678277678) (lf 882806686598234160) (lf 99516339626131)) (node (lf 1515577) (lf 7527091324072197799966) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 747682760361295894) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443654324) (lf 101164465455116) (lf 16443654324) (lf 16443654324))) (node (node (lf 10551960965571011592206) (lf 6346382602065745772560) (lf 1153049060304551992) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 91269867634726) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 81369229557780) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 1153055654958497812) (lf 1106053)) (node (lf 125906229502117) (lf 7895981161854204739600) (lf 972886377069412422) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 117659421818926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123160135041180) (lf 10402529328) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 900799099506311300) (lf 3359067) (lf 135251071254566) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 1008901980485435416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874309) (lf 1008918473160163404) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 140754334449752) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 123158389325848) (lf 7969741127546529169444) (lf 96217938911367)) (node (lf 101716973740197) (lf 819740899725983772) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966907023) (lf 972862741059141644) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 972852292208689160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782210711) (lf 918844280247222339) (lf 118753162035248) (lf 118209782210711)) (node (lf 106115288719541) (lf 123155906297886) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 1269840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986683961) (lf 8707691942095406694412) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 872488965) (lf 3408175) (lf 8560027923010472411158) (lf 872488965)) (node (lf 1035923583015338118) (lf 864770298930003984) (lf 140753058463824) (lf 1035923583015338118)) (node (lf 1614019) (lf 8855355988668131672116) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 1130512370469748792) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 24740957921293) (lf 3309933) (lf 118759604551736) (lf 24740957921293)) (node (lf 131403384971407) (lf 12885426200) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 698134917183275016) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 78074452492296) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035244958226898321416) (lf 10940022812) (lf 7969885242734605287460) (lf 10035244958226898321416)) (node (lf 9002857885867424645268) (lf 112160655638556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 828747553117241358) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488242360368) (lf 8560172030501967134728) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 48932092846089) (lf 117653516222499) (lf 140753326932016) (lf 48932092846089)) (node (lf 1548467) (lf 100067101294636) (lf 1548467) (lf 1548467)) (node (lf 5973385241) (lf 2097403) (lf 5973385241) (lf 5973385241)) (node (lf 141303419248833) (lf 135249460641806) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 1153022669743390742) (lf 13221666949)) (node (lf 3825508361) (lf 117657408552976) (lf 9003074085033454960744) (lf 3825508361)) (node (lf 1026932878649893058) (lf 7896125297933001785398) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876163) (lf 1062957274601717828) (lf 1876163) (lf 1876163))) (node (node (lf 112710479126669) (lf 3375485) (lf 13288210502) (lf 112710479126669)) (node (lf 35737416622097) (lf 1080987063388209176) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 85221278613512) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1153003977105915912) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 900814488306475052) (lf 1098969576328527910) (lf 14161191059)) (node (lf 101717107859607) (lf 94568603549726) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 828747553519894548) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164980977407000588) (lf 774698303697911824) (lf 972878680488017976) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 11543412780) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 1071946881670430756) (lf 778267) (lf 778267)) (node (lf 3416479) (lf 9932505108) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 127554355527716) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 963857187447488536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 12885590080) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 129752774836304) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750407) (lf 1080943082922860560) (lf 134154915053656) (lf 25840603750407)) (node (lf 12282405043) (lf 774704903452196892) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939107644646129676) (lf 1130484879725854732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 7969732104954111623176) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 98966516703378) (lf 12080930868) (lf 1062950674377408560) (lf 98966516703378)) (node (lf 4362543159) (lf 864777995511398430) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 1130533258909286422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 118756651761676) (lf 2023543) (lf 2023543))) (node (node (lf 855771350710796430) (lf 702640712344371216) (lf 1153055657374416952) (lf 855771350710796430)) (node (lf 1564735) (lf 8855301942174068244526) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 1044926383417786406) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 1098959680723877908) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 101165136543766) (lf 1597573)) (node (lf 1026919682161262724) (lf 7084333429808762830864) (lf 8560262136579375169606) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 7084369478396991160372) (lf 141300197744825) (lf 141300197744825)) (node (lf 6376054815) (lf 127553751547952) (lf 6376054815) (lf 6376054815))) (node (node (lf 109960827576452) (lf 3375457) (lf 13288128560) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 864790088797028376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 8855446073854818779212) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1130537662458789992) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 1597464) (lf 1153012775078117412) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 864776895999770652) (lf 103916265447573) (lf 103916265447573)) (node (lf 122059348295822) (lf 1062934733606715404) (lf 122059348295822) (lf 122059348295822)) (node (lf 1974385) (lf 1098953083654111240) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 109956800512067) (lf 134148203872304) (lf 963870386419851410)) (node (lf 12416630964) (lf 7379481350381815316524) (lf 12416630964) (lf 12416630964)) (node (lf 48934106603593) (lf 15570526312) (lf 48934106603593) (lf 48934106603593)) (node (lf 7047159865) (lf 8707836057283482812428) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 747680006884605974) (lf 2483134469)) (node (lf 3825524773) (lf 7527172381168909221904) (lf 140753863868496) (lf 3825524773)) (node (lf 1613893) (lf 12080283700) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 1130531062167699512) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3285391) (lf 134152767569976) (lf 42334217805837)) (node (lf 855780147877691534) (lf 1080973869248479256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107668906121) (lf 16845438984) (lf 128107668906121) (lf 128107668906121)) (node (lf 925801) (lf 666607514862911496) (lf 925801) (lf 925801))) (node (node (lf 79724190736521) (lf 774706001822973982) (lf 1153030367264423972) (lf 79724190736521)) (node (lf 65424633258007) (lf 10469670940) (lf 65424633258007) (lf 65424633258007)) (node (lf 12396644407632368042000) (lf 1130531059349127182) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419363561) (lf 7969885227341442498568) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84628054252196339615170568) (lf 688163) (lf 882806687403638840) (lf 84628054252196339615170568)) (node (lf 1564851) (lf 8855301941074556616748) (lf 1564851) (lf 1564851)) (node (lf 5973286937) (lf 137999715532836) (lf 5973286937) (lf 5973286937)) (node (lf 141303352131776) (lf 1062927584633159694) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 140747555340310) (lf 2617319431)) (node (lf 7046897713) (lf 783712100156669976) (lf 7046897713) (lf 7046897713)) (node (lf 1026932878448541828) (lf 8855401025763917086774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892547) (lf 1107993270875504708) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835717) (lf 3473789) (lf 134153707094086) (lf 112711552835717)) (node (lf 3288702993) (lf 6420178592157042720796) (lf 3288702993) (lf 3288702993)) (node (lf 44535388921925) (lf 1044920334828765192) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1153029267886997542) (lf 1220629)) (node (lf 135801968418967) (lf 8264925058224903012382) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762089264516544363790356) (lf 1044920335634071572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 81373255860236) (lf 7852679253) (lf 7852679253))) (node (node (lf 103914386137229) (lf 900799095143333904) (lf 140749837041720) (lf 103914386137229)) (node (lf 4094074925) (lf 123156845821996) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 91269867372582) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 135250937036836) (lf 11208417415)) (node (lf 59926672416781) (lf 783720896249823256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 138005084799056) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365067) (lf 13087408144) (lf 130857453863016) (lf 87420906365067)) (node (lf 16308953267) (lf 7084333436405832597532) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 738675560435449868) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 747672308155727880) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1237015) (lf 900827140072210486) (lf 140749836845104) (lf 1237015)) (node (lf 466999) (lf 105563719991326) (lf 466999) (lf 466999)) (node (lf 122610110881943) (lf 16845668388) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 134149814779916) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140077751713934) (lf 6420178585559972954128) (lf 1153030369411907652) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 109962840309806) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 1071947981182058534) (lf 6510321741) (lf 6510321741)) (node (lf 3391763) (lf 9002893894868871446548) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 118757322850326) (lf 1597575)) (node (lf 30239724199943) (lf 95667175669776) (lf 9003074066341757288518) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 7896071253637961613364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 138004682096688) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 3490145) (lf 15838576688) (lf 13624254603)) (node (lf 61026184060967) (lf 12080021528) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 1080981565829988436) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 900805692213452828) (lf 1062939679261065252) (lf 44531361898509)) (node (lf 134702591025301) (lf 7527172387765978988572) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978770662473870) (lf 1130537656284774412) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 828737103596027912) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759301653) (lf 13422362691) (lf 1062968266563715120) (lf 31337759301653)) (node (lf 499763) (lf 8855220876281263800364) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 16846258284) (lf 6510288983) (lf 6510288983)) (node (lf 1693417238545760312) (lf 91268994875406) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 1071939182068629526) (lf 9463472261)) (node (lf 3288653833) (lf 918813494458548240) (lf 9003056061838852423768) (lf 3288653833)) (node (lf 97926681115943860034904130) (lf 131953475846196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589652184) (lf 891820488761327684) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112709673787531) (lf 3252619) (lf 13153992772) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 13690830872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044953874296258696) (lf 1130494775062216712) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110461640) (lf 1153002877594271752) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731948684) (lf 10940039198) (lf 8781695104366632828964) (lf 9731948684)) (node (lf 93696104703966975552176150) (lf 8855446047466539712540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 101553901350691461164236816) (lf 140754333843470) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140753663541480) (lf 972852292208951304) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 253979) (lf 14362001475) (lf 9002893914660080746552) (lf 253979)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 14564376776) (lf 1130511269615927332) (lf 14564376776) (lf 14564376776)) (node (lf 3187075) (lf 8707908115977032499214) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 8781713111068560949270) (lf 4764852231)) (node (lf 10920940896786848202760) (lf 963856087935844376) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12027664485213765386246) (lf 131953610063926) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 1044943975603830854) (lf 1925283) (lf 1925283))) (node (node (lf 7527046280383705464964) (lf 79169333690384) (lf 15570108496) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 711654508668895260) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194605) (lf 118756383326216) (lf 7584194605) (lf 7584194605))) (node (node (lf 46731190542357) (lf 918829992434565166) (lf 8560262118987189125158) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 8855247890182446678046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400518164) (lf 1107970730417373204) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 7969669056758351577100) (lf 7852564565) (lf 7852564565))) (node (node (lf 990895282651873420) (lf 1008885487810838544) (lf 1153040264211398712) (lf 990895282651873420)) (node (lf 499757) (lf 819750795330633774) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 882796796832153638) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 9002749779680795328532) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1140924423) (lf 3375445) (lf 107763280150566) (lf 1140924423)) (node (lf 90673421238059478307651620) (lf 1008900880973791256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 17181925456) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 100066497314840) (lf 134156257230956) (lf 96216999387271)) (node (lf 64324987412517) (lf 8855220867485170778140) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097464516) (lf 85221546786828) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 8560036922513145774088) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 900825483422728227) (lf 1062957271447273520) (lf 47832447049751)) (node (lf 4362543157) (lf 8855355976573503766558) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 1269808) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 7969732107153134878732) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1351843) (lf 711647911599128592) (lf 1107993268392165444) (lf 1351843)) (node (lf 12953575599) (lf 8855355985369596788782) (lf 12953575599) (lf 12953575599)) (node (lf 761941) (lf 1130538757541249062) (lf 761941) (lf 761941)) (node (lf 3277079) (lf 1098959680724140052) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 8707908119275567382548) (lf 286725)) (node (lf 3557138469) (lf 7084324422609508073488) (lf 1153049061109858372) (lf 3557138469)) (node (lf 1581121) (lf 11677630510) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 138001863180336) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3359063) (lf 129753513033766) (lf 110510650499207)) (node (lf 103915460010125) (lf 918829986595848216) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 123158724870216) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1130537661385048152) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 5637693464) (lf 17181868148) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 8264952078723155656732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062970472097415308) (lf 891797947766325260) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 882780298319101960) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 12885450816) (lf 1062958370958917680) (lf 118209782145171)) (node (lf 532537) (lf 8265105202209998159902) (lf 532537) (lf 532537)) (node (lf 8191327264458147414166) (lf 16845930564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913337) (lf 1107962482066325516) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597587) (lf 3375405) (lf 17181098006) (lf 1597587)) (node (lf 127005338427527) (lf 8264961079325340647440) (lf 1062977062656868432) (lf 127005338427527)) (node (lf 581699) (lf 109963242962996) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 17181925424) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559947) (lf 3309923) (lf 107764488110136) (lf 15944059559947)) (node (lf 91277957943850287122169870) (lf 105558753935384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 123159664394326) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 5534653800828964536328) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 107212853379100) (lf 9002839860469435924516) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 918820091528314908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395921) (lf 747682759824424974) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 1153022668803866632) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759285257) (lf 1080976073842098252) (lf 1099005860212703280) (lf 31337759285257)) (node (lf 417835) (lf 8855247897879028072492) (lf 417835) (lf 417835)) (node (lf 53332287332377) (lf 16510050422) (lf 53332287332377) (lf 53332287332377)) (node (lf 208914994659388) (lf 127552879132686) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 7969822184643240591382) (lf 11074117765)) (node (lf 3825606693) (lf 1080943082922999824) (lf 9076897081329353392216) (lf 3825606693)) (node (lf 125907840344261) (lf 7896107283534492270646) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 1130522266879852612) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3539321) (lf 134153572876356) (lf 95117487743109)) (node (lf 4362477615) (lf 1008923970718318616) (lf 4362477615) (lf 4362477615)) (node (lf 12175328511995280900106) (lf 882790748243132424) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 131957033566408) (lf 7969669054559328321544) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 82814444134824463330082835) (lf 810742501865848876) (lf 972868784883105830) (lf 82814444134824463330082835)) (node (lf 105015777091751) (lf 7527046288075924013086) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309182611) (lf 1130494775867523092) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 8560262102494514708488) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 16107724912) (lf 9002902921859335503928) (lf 1269899)) (node (lf 2056347) (lf 112161729380396) (lf 2056347) (lf 2056347)) (node (lf 761931) (lf 1130531060825522212) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 675621313334919188) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 108862657576996) (lf 9597689991)) (node (lf 15772000427) (lf 864777994168942616) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 112163071557696) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 138003205521488) (lf 7315726437) (lf 7315726437))) (node (node (lf 25839664226311) (lf 900799095143686160) (lf 2097232) (lf 25839664226311)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 140754333794312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 17180983304) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626117) (lf 13087653934) (lf 101160438923312) (lf 99516339626117)) (node (lf 35737953558581) (lf 8264961087021922041886) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232641372183) (lf 85222217875478) (lf 52232641372183) (lf 52232641372183)) (node (lf 134706416615604) (lf 107761535320076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960982613777399830) (lf 6420169578360718196752) (lf 8781713129760258621496) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 7527136368864564609070) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 137999850012710) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 972858889278455828) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 90170020102166) (lf 1138821)) (node (lf 810742502000967812) (lf 8855211853688846254096) (lf 1044943972181082182) (lf 810742502000967812)) (node (lf 1441187619047702576) (lf 8855446057362144362542) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826911) (lf 16844980272) (lf 1826911) (lf 1826911))) (node (node (lf 900799099506311300) (lf 3391835) (lf 17181229094) (lf 900799099506311300)) (node (lf 1062952877763674276) (lf 1080959575597105176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 1080976068271833164) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 286744) (lf 8707610890496253411364) (lf 10671480967)) (node (lf 101716973740181) (lf 8264961085922410414108) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040648847) (lf 1130522263121756172) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 1044909887320358920) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145159) (lf 918844288233209928) (lf 127550328799280) (lf 118209782145159)) (node (lf 105565532897460) (lf 131951999451166) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 2056272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 9002839847275296391180) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 8707601875600417259542) (lf 1409359877)) (node (lf 1035927981061849222) (lf 8265006115321614434320) (lf 1071986461069115472) (lf 1035927981061849222)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 1585320401323098192) (lf 101165472284728) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42333143965709) (lf 3342701) (lf 127555697705016) (lf 42333143965709)) (node (lf 105015105872015) (lf 109956800512024) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 698139315229851656) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 639585917098639368) (lf 1908841) (lf 1908841))) (node (node (lf 10035389073414974177288) (lf 10469531676) (lf 8560181053094384680996) (lf 10035389073414974177288)) (node (lf 1499191) (lf 963856087936303132) (lf 1499191) (lf 1499191)) (node (lf 62127843385361) (lf 882790748645785614) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312604388730732592) (lf 8707745983091911983112) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330428896601853558792) (lf 117660831105108) (lf 140753863868464) (lf 10330428896601853558792)) (node (lf 1548459) (lf 7527136367765052981292) (lf 1548459) (lf 1548459)) (node (lf 6510288969) (lf 747687708499165220) (lf 6510288969) (lf 6510288969)) (node (lf 17248944352) (lf 17181032462) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 9076680872263355498518) (lf 13221798021)) (node (lf 7046897701) (lf 123154966773776) (lf 1153051262549065832) (lf 7046897701)) (node (lf 918844288368394372) (lf 112162400469046) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 1130533261996294212) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3391869) (lf 118760544075846) (lf 112711552868493)) (node (lf 62126769446959) (lf 15033171992) (lf 62126769446959) (lf 62126769446959)) (node (lf 1925323) (lf 137997836746760) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 140748628820006) (lf 12013723795)) (node (lf 135802102669479) (lf 7084333437505344225310) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610133) (lf 1130504671472320532) (lf 64327403610133) (lf 64327403610133)) (node (lf 9224480056519836713138) (lf 1153049057083326472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606868) (lf 783705503086870544) (lf 1044936275599687736) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 1130534359360454692) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 101165002326036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 129753378816036) (lf 10134610055)) (node (lf 1417261) (lf 1008893184392282136) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 8855401031261475225664) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 138004547862608) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961376916589078724614) (lf 1080971122617221136) (lf 135254426697816) (lf 9961376916589078724614)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 698140415009931276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 8707601867903835865096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 98966046916740) (lf 12080144436) (lf 1071957873766367280) (lf 98966046916740)) (node (lf 35737953558553) (lf 7896071241543333707806) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748167) (lf 1107970730551590934) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 127552744914956) (lf 7986798679) (lf 7986798679))) (node (node (lf 999886538786652302) (lf 8855139796094808195088) (lf 1153056756886061112) (lf 999886538786652302)) (node (lf 4362592311) (lf 105564793733166) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 1130531060959739942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408145) (lf 7969822183543728963604) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 107762206408726) (lf 1138823)) (node (lf 8412526040113556504708) (lf 7527055287578597376016) (lf 1153040265150922822) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 8264961099116549947444) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321431) (lf 138004279394352) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3408225) (lf 655408) (lf 1006739467)) (node (lf 1062952877763625100) (lf 900818886352863256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333810761) (lf 123158993305676) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 711654507528044572) (lf 828752495148138532) (lf 1187857)) (node (lf 134702859493557) (lf 8265006121918684200988) (lf 134702859493557) (lf 134702859493557)) (node (lf 130855441318030) (lf 1130533258238197772) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946281) (lf 140746615554056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870385950048390) (lf 109964249694280) (lf 135247849717808) (lf 963870385950048390)) (node (lf 12886417590) (lf 7527055302971760164908) (lf 12886417590) (lf 12886417590)) (node (lf 5973401685) (lf 16846225512) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825528) (lf 9003074034455920082956) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 82468741185558) (lf 4630618117)) (node (lf 2617548809) (lf 900799095949033488) (lf 140753998102608) (lf 2617548809)) (node (lf 46734412161093) (lf 117659824472116) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 1071957876786708536) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 135252279214136) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 13422362648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1044953874296258756) (lf 738675560167014408) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 860233) (lf 6789068426640514777096) (lf 860233) (lf 860233))) (node (node (lf 79724123619464) (lf 918821190502998046) (lf 8560262117887677497380) (lf 79724123619464)) (node (lf 65424633159703) (lf 8265105201110486532124) (lf 65424633159703) (lf 65424633159703)) (node (lf 12396716465226405969936) (lf 1071941932995690510) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 8560181037701221892104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10330573028832560988168) (lf 1335380) (lf 7969876246530466807864) (lf 10330573028832560988168)) (node (lf 1564843) (lf 105564659515436) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 828752501791981604) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303352131776) (lf 8707691943194918322190) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 1153040261929697302) (lf 4764803079)) (node (lf 7046832137) (lf 810733698323546136) (lf 7046832137) (lf 7046832137)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1130538759554515012) (lf 1892515) (lf 1892515))) (node (node (lf 112711552966797) (lf 3506557) (lf 135253218738246) (lf 112711552966797)) (node (lf 7583703085) (lf 6641539521041959993372) (lf 7583703085) (lf 7583703085)) (node (lf 44535388921869) (lf 1130531058946473992) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 107761266884616) (lf 7584194667) (lf 7584194667))) (node (node (lf 15944596496403) (lf 11544059948) (lf 972868784883367974) (lf 15944596496403)) (node (lf 105015642742935) (lf 8855220868584682405918) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 1130531059751780372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958549) (lf 7969660049559096819724) (lf 958549) (lf 958549))) (node (node (lf 846763051944411276) (lf 918813493921251344) (lf 8560262128882793775160) (lf 846763051944411276)) (node (lf 4094074909) (lf 131952938975276) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 137999849750566) (lf 1810635) (lf 1810635)) (node (lf 3522823) (lf 134150351650836) (lf 3522823) (lf 3522823)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 17181212708) (lf 13355901063)) (node (lf 59927477723173) (lf 810742494416699416) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 131954281152576) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 135250333057104) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387275) (lf 85766403489816) (lf 134155988795496) (lf 96216999387275)) (node (lf 16308920467) (lf 783712102706954268) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 1130493675819008012) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152620) (lf 6789149491433807593480) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 30238650343447) (lf 1008913531129298998) (lf 891820483057057840) (lf 30238650343447)) (node (lf 3825655833) (lf 7896107270340352737310) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 11141341222) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805189939383) (lf 135249326424076) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 6715326490739862650896) (lf 972885277557784644) (lf 303139)) (node (lf 4228309023) (lf 918829987132964910) (lf 4228309023) (lf 4228309023)) (node (lf 794717) (lf 1130534359494672422) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 9002902902068126203924) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 127553416003606) (lf 1204363)) (node (lf 56628540203047) (lf 7527082309176361648144) (lf 1044953867785797712) (lf 56628540203047)) (node (lf 140750441922748) (lf 8265006135112823734324) (lf 140750441922748) (lf 140750441922748)) (node (lf 14967038111) (lf 134150821412912) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476787339) (lf 3514795) (lf 15972810800) (lf 11476787339)) (node (lf 61026184060943) (lf 864791188308672536) (lf 61026184060943) (lf 61026184060943)) (node (lf 99135754527527676485877828) (lf 14362001492) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1108016360619688046) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 900827138327379996) (lf 1098968476816900132) (lf 26939175854089)) (node (lf 103915996881045) (lf 900805693018800156) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395977) (lf 1107970729880502284) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 7969822176946659196936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346069) (lf 13423370312) (lf 1071975465952673840) (lf 48929945346069)) (node (lf 499755) (lf 95669054717996) (lf 499755) (lf 499755)) (node (lf 53332287348761) (lf 15973179502) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056435) (lf 9529851918) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 1098960780235505686) (lf 10000343173)) (node (lf 7046832167) (lf 7896125277042280857616) (lf 9076843038133824847960) (lf 7046832167)) (node (lf 97926090784102505085681668) (lf 864791189650931766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3375481) (lf 118760409858116) (lf 95118293049483)) (node (lf 3288719405) (lf 117653516222488) (lf 3288719405) (lf 3288719405)) (node (lf 1044953874296242312) (lf 85221278351368) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 131957033582820) (lf 82472499068936) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731948680) (lf 10603749406) (lf 1153049058962374692) (lf 9731948680)) (node (lf 93696104730989123407757334) (lf 123155772080156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 10403086356) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 1044909887320621064) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 221203) (lf 14362894422) (lf 1153029269094957112) (lf 221203)) (node (lf 1466523) (lf 918828887621337132) (lf 1466523) (lf 1466523)) (node (lf 123159866687688) (lf 891802896575283236) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195139) (lf 9003074035555431710734) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 91270471270436) (lf 2617434119)) (node (lf 1400875) (lf 1008892084880637976) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 109964048269376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 1130531063107223622) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582794) (lf 702640711203520528) (lf 15838576720) (lf 7527046286980976582794)) (node (lf 4362477585) (lf 7895918118056491204636) (lf 4362477585) (lf 4362477585)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 127552476479496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 918841538044854318) (lf 8707908129171172032550) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 98966650126366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 10403102742) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461))) (node (node (lf 8117414155484147122316) (lf 1080943082922508304) (lf 8707908139066776682552) (lf 8117414155484147122316)) (node (lf 499741) (lf 7896026214343152943150) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 1130511269750145062) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 747678907372978196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1677860873) (lf 3391829) (lf 108862791794726) (lf 1677860873)) (node (lf 90673421238059478307651596) (lf 1080958476085461016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 1008916274136907848) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 1044953871208480856) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 105564055535640) (lf 135255768875116) (lf 9731956871)) (node (lf 31339638464533) (lf 95667980976156) (lf 31339638464533) (lf 31339638464533)) (node (lf 990904631520952460) (lf 137998104920076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994217999302828) (lf 8707610875103090622472) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47832446984199) (lf 900825483422752832) (lf 1098986069003108400) (lf 47832446984199)) (node (lf 3825639449) (lf 112160789856286) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 2056240) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 828739301008605196) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 8855148803294062952464) (lf 140750642348100) (lf 1368227)) (node (lf 12953575583) (lf 112161863598126) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 140754334040102) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 1107966880113098772) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 1153049057888632852) (lf 90119)) (node (lf 88255274414894044026257412) (lf 7527046280379342618640) (lf 9003074065242245660740) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 8265105211006091182126) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101304989) (lf 108862053597232) (lf 15101304989) (lf 15101304989))) (node (node (lf 110510650499205) (lf 3408215) (lf 130853024677926) (lf 110510650499205)) (node (lf 130304812884133) (lf 95663149137944) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 131954818023496) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130538760896692312) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 13086916632) (lf 747687701318516772) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 8855247889082935050268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13624729743) (lf 85221547048972) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 891787497708060680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 13087801408) (lf 1098987168514752560) (lf 100615985488007)) (node (lf 4362543129) (lf 8855401012569777553438) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571222) (lf 13288824902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 7231952416195958210572) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 6125057705276382412822) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 100065222246416) (lf 1071984262045827152) (lf 819750800901554310)) (node (lf 614467) (lf 918833285667848244) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 882806692436803640) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888523) (lf 3178861) (lf 108863999754296) (lf 24740957888523)) (node (lf 96218744414351) (lf 963875879145439256) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 131955757547606) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 76974940848136) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 1080949679992627228) (lf 7969876235535350530084) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 8265060165114212745244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843418129) (lf 1130494775464869902) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 882780299124572168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48929945329673) (lf 13690830915) (lf 140753058463792) (lf 48929945329673)) (node (lf 11584834534455200006170) (lf 98967589650476) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973385289) (lf 16846340214) (lf 5973385289) (lf 5973385289)) (node (lf 208914457788476) (lf 129751902421006) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 9002839852772854530070) (lf 13221601413)) (node (lf 3288637449) (lf 9664364560) (lf 1153056759033544792) (lf 3288637449)) (node (lf 112713432342661) (lf 109963377180726) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1044942876092203076) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 3187075) (lf 135253084520516) (lf 112709673787525)) (node (lf 3288719377) (lf 1080981565829988376) (lf 3288719377) (lf 3288719377)) (node (lf 1679563) (lf 1130511267736879112) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 9002686722688942260232) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 1044926379994775590) (lf 10134659219)) (node (lf 105015777091735) (lf 7895981169550786134046) (lf 105015777091735) (lf 105015777091735)) (node (lf 1089988771729391762) (lf 85222083657748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 8707836055084459556872) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 702640708586242064) (lf 9076689898154307928120) (lf 1286173)) (node (lf 9224227824150015983770) (lf 1008900880974118956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 1062939682415673380) (lf 778323) (lf 778323)) (node (lf 3326211) (lf 7969669061156398088212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 11006509092) (lf 10134560903)) (node (lf 11745452171) (lf 900806791724777496) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 1008911876090396736) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 127553751547984) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603766799) (lf 918841536031588368) (lf 127557845188696) (lf 25840603766799)) (node (lf 3691421747) (lf 6715389547731715719196) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 1130481581190922252) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 738665108900970504) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733704834072708) (lf 98966985932852) (lf 972878680487821360) (lf 810733704834072708)) (node (lf 31339772813337) (lf 8855256897381701435422) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 882790749182656534) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 108861046964236) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960982613777399822) (lf 6641530507245635469328) (lf 1153051259327840312) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 864786791604420654) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 972868789379727398) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 1044916484390125588) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 91269531746326) (lf 1204357)) (node (lf 1026919682631049378) (lf 94567664025616) (lf 1062958370958999622) (lf 1026919682631049378)) (node (lf 1441187619047669808) (lf 123156980039726) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510338135) (lf 118757658394672) (lf 6510338135) (lf 6510338135))) (node (node (lf 109960357789828) (lf 3440987) (lf 12348489776) (lf 109960357789828)) (node (lf 1062944631225090188) (lf 11677319192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745221) (lf 13690896460) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1071984265065775208) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222791) (lf 1335320) (lf 9002758795676143108132) (lf 11745222791)) (node (lf 99517816152213) (lf 100066027552796) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040845455) (lf 1044920335097200652) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 1062924286098276360) (lf 16040911023) (lf 16040911023))) (node (node (lf 819742003734659206) (lf 109956800512035) (lf 129749620490288) (lf 819742003734659206)) (node (lf 105565532897460) (lf 6715398563727063498796) (lf 105565532897460) (lf 105565532897460)) (node (lf 1777753) (lf 14496784472) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 7969876222341210996748) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 9002749780780306956310) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8855301925681393827856) (lf 1099008059235991632) (lf 8486322024707295297670)) (node (lf 1663171) (lf 963869282075836468) (lf 1663171) (lf 1663171)) (node (lf 141302345490649) (lf 138001057972280) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 42334217707533) (lf 3162479) (lf 129754720993336) (lf 42334217707533)) (node (lf 131404458746023) (lf 963880277192015896) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 698140414741495816) (lf 119310502109321) (lf 119310502109321)) (node (lf 860263) (lf 5534689829625983565832) (lf 860263) (lf 860263))) (node (node (lf 10035389090457605750796) (lf 13087506460) (lf 9002902910864219226148) (lf 10035389090457605750796)) (node (lf 30239992635415) (lf 1008892084881096732) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192721) (lf 85221681266702) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 1153029265873731592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573011789929414664) (lf 131948912214083) (lf 140753998102576) (lf 10330573011789929414664)) (node (lf 1548443) (lf 7896071249239915102252) (lf 1548443) (lf 1548443)) (node (lf 53332287234073) (lf 1130494776941264932) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248944320) (lf 828740400520232974) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 1105927) (lf 3178821) (lf 972859988790345750) (lf 1105927)) (node (lf 7046733833) (lf 131951059927056) (lf 9076897090125446414440) (lf 7046733833)) (node (lf 8412634141899923931268) (lf 1008906378532257846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 1071964473856475204) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3416479) (lf 127556637229126) (lf 95118293049477)) (node (lf 62125695688721) (lf 16107044888) (lf 62125695688721) (lf 62125695688721)) (node (lf 1663115) (lf 972862740790706184) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 8560118003799113007142) (lf 14161207443)) (node (lf 135802102669463) (lf 783713202218582046) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 85222083919892) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 78074720927756) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 810727101253746704) (lf 1062950674377605176) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955020955674) (lf 1130537657895387172) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3482023) (lf 9932767252) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 130852890460196) (lf 11208351879)) (node (lf 26941055082509) (lf 1080950779503951896) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503777927) (lf 117660629778496) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 138004682096720) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448974183116652550) (lf 10939924496) (lf 17181638744) (lf 9961448974183116652550)) (node (lf 16308936883) (lf 8855211860285916020764) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871749) (lf 9395462156) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 9002749773083725561864) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733704834072708) (lf 13087703092) (lf 1098979471933243440) (lf 810733704834072708)) (node (lf 4362543159) (lf 8265006123018195828766) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 140754333909014) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 129751768203276) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459926) (lf 85771570872336) (lf 7969885260326791331908) (lf 999903581552459926)) (node (lf 4362592303) (lf 7527172397661583638574) (lf 4362592303) (lf 4362592303)) (node (lf 1810525) (lf 1062940781927301158) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 9002839851673342902292) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 108861718052886) (lf 1204359)) (node (lf 1368103) (lf 783705505637187600) (lf 8707908146763358076998) (lf 1368103)) (node (lf 106115624304824) (lf 100067638165556) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 129752774836272) (lf 1843423) (lf 1843423))) (node (node (lf 9597722763) (lf 3440993) (lf 14496235568) (lf 9597722763)) (node (lf 1433647) (lf 963869282075574296) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 131955086458956) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 140753058881640) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 783715955829489692) (lf 972867685371478052) (lf 9346855575561)) (node (lf 101716973625493) (lf 8855301932278463594524) (lf 101716973625493) (lf 101716973625493)) (node (lf 130856783528078) (lf 1071941932861472780) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 7231952413996934955016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851398) (lf 963880284506996808) (lf 17180524592) (lf 963870386419851398)) (node (lf 12886417588) (lf 783720898799976492) (lf 12886417588) (lf 12886417588)) (node (lf 48934106603545) (lf 15838576667) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862694456) (lf 1153055654421626892) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 972859988790083606) (lf 4630683653)) (node (lf 7046750245) (lf 8855337954478412857360) (lf 8707908156658962727000) (lf 7046750245)) (node (lf 55531042086981) (lf 8855446060660679245876) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668572) (lf 1130537659237564472) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 86321394720907) (lf 3457393) (lf 17181376568) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 112155823800344) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 972888033719779464) (lf 1130493675550572552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789404873) (lf 666607517010395144) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724123619464) (lf 86867056287774) (lf 8707836070477622345764) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 8855401011470265925660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396716473473078755344) (lf 1130534357884059662) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507124990184) (lf 8707754990291166740488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573028832560971784) (lf 688195) (lf 8560172056890246201400) (lf 10330573028832560971784)) (node (lf 1564827) (lf 7527172396562072010796) (lf 1564827) (lf 1564827)) (node (lf 123159866687688) (lf 1130504672546062372) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303352131776) (lf 9002839848374808018958) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 8707908120375079010326) (lf 1543626759)) (node (lf 7046897673) (lf 900805692213133336) (lf 7046897673) (lf 7046897673)) (node (lf 56630687883271) (lf 8855446061760190873654) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 17181491270) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 7084261378811794538524) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551710789) (lf 1130533257969762312) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 108860778528776) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190509587) (lf 13087637548) (lf 1062940778772955174) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 95668115193886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974708232082422267924) (lf 1098963531162615828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958517) (lf 82472767504396) (lf 958517) (lf 958517))) (node (node (lf 990878240020267148) (lf 79170474541072) (lf 9002983986652628320312) (lf 990878240020267148)) (node (lf 499765) (lf 8264952088618760306734) (lf 499765) (lf 499765)) (node (lf 2056413) (lf 828753601303609382) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 135249863294996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 11140464678) (lf 13356032135)) (node (lf 59926403915789) (lf 918828887084204056) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 918844280784126024) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 138005219033168) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 94568939094040) (lf 135255500439656) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 7895990175650529263644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 747682759690207244) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 7231871349203642138632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47830836387863) (lf 12215148598) (lf 107757508788272) (lf 47830836387863)) (node (lf 4362543157) (lf 109961766567966) (lf 4362543157) (lf 4362543157)) (node (lf 119311441649815) (lf 16845684774) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 17181016076) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 319523) (lf 7084261372214724771856) (lf 1044942872669454404) (lf 319523)) (node (lf 4228243487) (lf 7896125293534955274286) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 1098969578946330662) (lf 6510321693) (lf 6510321693)) (node (lf 3293461) (lf 972858889278717972) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 129752439291926) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 810727103401459728) (lf 1062968266563715152) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 105565196386356) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826975) (lf 138005084799024) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3539297) (lf 16375513136) (lf 13624270987)) (node (lf 61026049777679) (lf 1008906378532012056) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135164195684672269221896) (lf 1080987063388209236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 1130538762775740532) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 918820090991370268) (lf 140748494602276) (lf 44531361898505)) (node (lf 134702322458773) (lf 8265042150715703230492) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 1130538755796418572) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 8560117987306438590472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759301641) (lf 112155823800387) (lf 140751984590896) (lf 31337759301641)) (node (lf 499739) (lf 7527082324569524437036) (lf 499739) (lf 499739)) (node (lf 5973401625) (lf 16846274670) (lf 5973401625) (lf 5973401625)) (node (lf 2056427) (lf 101164599672846) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 1107967979624464406) (lf 11074084997)) (node (lf 3825524745) (lf 8855355968876922372112) (lf 1153049062452035672) (lf 3825524745)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 107762542051396) (lf 876647) (lf 876647))) (node (node (lf 112710479093899) (lf 3408249) (lf 127556503011396) (lf 112710479093899)) (node (lf 35737416622125) (lf 123151745450008) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663051) (lf 137997836484616) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 675614714117668872) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731932296) (lf 13087522846) (lf 9003074047650059616292) (lf 9731932296)) (node (lf 101717107957927) (lf 131951865233436) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 738675560972320788) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1062924286098538504) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 15033172035) (lf 891813886658396216) (lf 1286299)) (node (lf 2056371) (lf 7896125292435443646508) (lf 2056371) (lf 2056371)) (node (lf 15034163400) (lf 1130512369127571492) (lf 15034163400) (lf 15034163400)) (node (lf 3219847) (lf 82473304375316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 11006246948) (lf 4764917767)) (node (lf 3154485291) (lf 1080949679992307736) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 918839882737614912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 1130533262130511942) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980775231620) (lf 878287698908119056) (lf 15972810832) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 8264852999531353325596) (lf 7583834161) (lf 7583834161)) (node (lf 59928820162573) (lf 1107970729612066824) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 129751499767816) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801187861) (lf 1008913530592428078) (lf 1153049059096592422) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 16845553686) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443654372) (lf 91268860657676) (lf 16443654372) (lf 16443654372))) (node (node (lf 1302559) (lf 9663873040) (lf 9003056044246666379320) (lf 1302559)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 891803996086911014) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 9002758786880050085908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 11140726822) (lf 40133852274697)) (node (lf 90673421238057828838834188) (lf 11543085080) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874311) (lf 13422461000) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1130531064315183192) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 109955995164696) (lf 17181802604) (lf 96217938927759)) (node (lf 64325255864357) (lf 7379508363183486566428) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062962225558880396) (lf 828747552983023628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 105558753960000) (lf 140750642249776) (lf 84023517546404981246148614)) (node (lf 466997) (lf 963857187447930910) (lf 466997) (lf 466997)) (node (lf 135804653068487) (lf 12349300792) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805122822326) (lf 972854491231944716) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1400995) (lf 86871082516496) (lf 8560262135479863541828) (lf 1400995)) (node (lf 12819292335) (lf 963865983540953134) (lf 12819292335) (lf 12819292335)) (node (lf 761933) (lf 101165472088112) (lf 761933) (lf 761933)) (node (lf 3408153) (lf 140747421122580) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p36451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7a9d8c03b02664dea9d7c6770d811fa645d87e8a75b15dc23853ab801e002c0c748b3801606423fdc8b30ff50cae2598090864f0cac1d58326a753186c2318582a59301dc96453a78c2e18da9d2c03b0112005406d4197832e3f340d390aa832f06940d58fd08327065c00b8192a7474e8c9d2906b049642b29d2c24f04ae41829d1cedd1da6093476653a183f60114106539f87e21844984539d87120e14549539b898e144a3b4c7691fa242ac0cd901a8ed31da47e681a31f7d1da60d4819d20251d8e0a381668dfb1da432487628df3007405f92708c8f1bf432386f8a733181428253978bfe02bc98686e104fa4e5646988279172209a9c9c5190a22027c089539184be0a92466c687042920ae46688cf10554e3e04b80d683e30ebc1d4861903e14e36083802686870d241a183c6a717051c0c853898c8a4e1e3238710a70b177c2895383838203840f74b27815e2c9a95cc67f25714e060a3816ca6ff025c089537d8c3617b29bdc09701b51dfe3a187648ef71dec328877ea323463c8c8871523194a260e092890bd94de63029316a6ef0fec96e53738ba24dca9bac6170c6a4dce2ea85108c7710ac302845283df187c0f746398c76174431c4839918620e29b8c76f15414dbe215868308a54db6146829504c6036296bc40325ad4dae1a7858483b706fc0ed53698c3218d29b3c09701b14d960ff8263004d4d8e1fd8416a6c303f409e535f80321982922c69508bb109422e444b8856112a8f4d1e90f1e1e348ec51e9a3d21e4c922535d884a018422f535b88560104229535985d60f1a8eac7850f0647529abc04b02d14d560fe86a30cc14d4e25886baa6a3185c289534f8d4601a4115534d8eae1d5450f534b91921f629a4c1271ee54d1e993887490b3216446387d6a68b387c9a1c7811c414d0673987811ced4cfe13082b285fb38dc17e8d58a67b057c3aa8d58a677154499cc8d110ff230c43f5337885612bc99ac04108a14cce871878121c14cc6330879d0e8e17b2997c6970d7920760fa881d040d4cb61f784088f9723343e588950c4d230646887970f9b1f34460532b8bea1e82994c423087d11662128458a64f231c42c5325a64a4c9c841823120d54c9e124823d20b94c9682f9099046e41da991c5d90bd613f2990c06701152746032806b0a2527264ec89d102f6272298fc3d70f454c763af93158f3a4c5298dc4230cce122c21f531984c20f1a98bc6170c694c563a285eca627098404e8112a6234c4409381191f454c467a781211ed103860a3816881bb037400680e0a6134c24313530f83760fd40ba81e4a5ef0fbc97b530d87b61b843d3530b8c524c2620688899136227442444ed838207ba273c4e70b8a13b2210c613037605dc0f181718ad6222440a416b82d6003c0b8441f83f600fc34283190425024e21083a9083d0246049800b01214c1e03380908f7f012c22647bd80121efc3de480191862002982c67908954c0e0fe834b04591fde09290948f8b1f143fb53018aea11c297fc09d054e044a97ec6770d794bee17983c6a5f30bac1ac52f787a2103297ac04b02d94bce00e8190a5e3051c0ca52ef885607ec0268026a5db19fc279844a9a6f19fc2798452915f231c4574d359a6e34d42f652eb8d0e013422748559122215240dc8c910351df63a1877ca5d3152c556481f82920f1a3e4c7c9103d02860e280a0a5cf1a8435482b4a5bf181440cc4c709f91f4e40c86290fa6227a408d2df102108be0fe822ea5cb05340c752e3828e063a92cc60724b14b8608882b8a5bf236444952dd84c20ae296dc50d21954b669628628a5af187c0e0811103e14b0e0df92c2a5ab07f4354822ea5a70f8c20e52d190a61f8e45d87e2a58306fc96047f591661fd2967c7430ebd4b3630284fca597232442852c98d5208b2442c8d911094b1e4038894a58b499c44a48898f9a2222961c60925830f8c0ed481d90aa224440e52bf87c24a6a92dc60924b54af641988c310114aee3ab83d70f494ae636486f4a56f20cc46188d0a56b098415a52b38c8a1de2362c6c50f1a1e3c85546c5a15a1e4487346c38d86191436252b1a16643ac3c990f4a55f081483052ad85ca0c12955c7d111a94aa605186d325354a9e34f8778a54b0b8445bc07d1da11f3e3e788b6a4f70f6493d52a3a4ce4a52950c3e1082d4a561ea9294a53f03440ed529d83fe08041e3529b84c20a4294cc7850f0642aa395c6b30e554a5e3c1878121cd4a5630192938eae1e92948d27308154a3e4218807919e201a946d27308114a2e1c8908ea513053c0f74831919e20c2943c42f086217b2942c5950a7e1552941c53f0ad54a060698209052549fe45a872ca4fb1b6c13e527b8c061b6c3d3527985d649de13083e5078d49d60dc8603039949ce9338842a4e3076c0eb83e702d949be10c9076a4db180c3d248a18d061142425c7d310951eee3dd88a10c8520b645c882c90532364414526b828e009a934c1c103e122d645a9267919e2332932c84124c72364408526181460a4292fc3df082d49761f2828ca4b706fc06a925987d2076a406c3ef079e06e415f840d015621240e787d18fa22032208c807119e1fb20ecc1bf03b1103e2088399081d495e0dc85f7079e073292ac1bb0c220fc40f2462d899213ea315c62d0b8218aa929c6d1078217b2928c4cd0a21) (ReplayFast.packedGroup 6 0xa6482f4b75a64a519c8324b6196c22dd40ba8c4496c305e40bb8b6094cf517453354918082113e33c844ea91f1c3428a53978b764e5aa46c12120bd522e2ee8636a89b1a643605397a0ce4e5c035889d28995226386822aa90f0f8c0ec502b87fa07aa814d06120d6094c82f5027a04e40ac11e9028a90b10040f5548381360362a40c2ed02a151fe38686c2a8fb0bc40a8547b8c12075aa3cc54f18ed51de01a868d28864f0422f54758bba18d2a39c82f10a551c630c81eca8df41948348561201951b682e9061048241aaa35c67f286d51a6835879320c1519e035889ca8cb0104a31c6792809518626580a0a8bf36f46df85eca8bb187c0f6545b89ba4ca231ec63d2651516603388baa8af019c9d9800f117516f630b85bca8ab166c2d88aaea8a71a8423854518d1a1c9c22e944fa68e14e2a26d06b092a41a289dc7270e3e44eaa21c4dd26354fb60a388baa7cb176c2f18512a7730ffc1ac5397a0d211f483252b1a4fa1b0a94fc0b7004d49f63d58092a4e31004929c61924d1475630381d691b31ccc36148cfa62e185ca2048c98d4608aa463c6172735230e1968192917706440ca84011173187c93448a58d5211c244ec69b08e1226e98b861727c91fe60ce87f8912301cca21488f837e49c221fc423087d22361ed939691171e7c929487987b649f2362c6c5256121ce38c93ec90e31e048ea41cd837207320f0c1bb03c1079e0dd81e690db182494f420783ea081a0e7c1b9039d07460dc81d0839306e40e441cb8372072a21dc423087510f6211843c8887108c22141e5837607920f1c1bb03c5087e0fb821e88bf109422f4461884a1182426c48f2771018e4268062901f2134407486b913a226a41fc89d10e5200e44e88028f8f20fc3e347dd907e1f723e0c8910f811f0e44887c290c322444304869917221c2433c8b910cd208e45c88228fe322e43f84833918620ca3eac8cf0fa90e9e46783a6828b233c0a2483d919e21b23f9c8d90fe520de46c8836905f22ec43c47e191921f823dcc8c70f71190e45286428b9f223c2e747f39116173a3eac88d0b9d131643584c48f8321a426243a7907a0e9a174c82f05d105163f9814480c71f5403140098f8200223dcc7b900111f0e3e180088f8f1f1c004544b8cae1bd29efc05b27bd51263039368919b07ec466534f83fa4d3a922c06124891efe21587bea5430fec95052ed88564bb269bc42b1a6d4c162159304a5ff01bc97f5259837e49620a8c1c302a11d363ce874c84d707fc135422b83fa08aa114c1fd045107560df81d483af06fc0eb41dd837e077210ac1fb0429084e0fd8212841f07ec107421183f60842113c1fd044d1136215844c88a710ac22946d18f3e1b42238c42d08e10bde10082f68a8f10c42a3420d83f608320f6c1c103d907ce0e081f283d707040f5526d87ba49b2227c42b089d22a635288a8a78f01cc9e352d580ee4b52975c42b25d5511e1dd83b506b1511601386530455510e0fe819301fe089a14ac0f3004d0a3e14783ad052951062ea8516a87f1c3439b53b9806e4ee21afc4a9085a15d41af543d8ba24f962ea8512a4f319fc9f242af87fe49e2116c06903fa4d3c35182a9055e08b2189c415062550ee03493d0904320fc410422d845a50e619f83c6887f00d4057843ea86f131c28054358c364e6aa19c69f0eed50c602084af276550be3649250a85b178c2c6542b83fa0d343538228a853187ca13c4c70a211be630486f8a7a307f49e854258aee16ea43ec8cf10f94ee621186672771508e9478406a843052c2f6444188461102a0fc67d259d5076346845ca59307f4964541b8212009a964c34b25914f4635393d08aff1b24379417f828206740bf457b8afe15ea9d6c0752759506628585ec915310b403a858108e1146646488a88a2b14542ee85188fcb231c3f248b1917622c29f6c2730cd613849f65417807a023a9e2c67927891146215804708a1505608180909077236441d83a6a7a71a6c9e954138c2e18caa08c7430eed1bde33a86c90e5e1bda31ec63d08b9116e212845aa81f00f4045540d896616eaa05c1fd2591502601e8088a80f19dc399932e8efb1a643be540588561142a01c45d280303bc3f4885ca7ff1a6435e53fd8bc617742c153d78d7a198413487070571214642888c900c24f5a9fdc69d27f312c49ec47f9806e152c0a0844102fe213c46387f8a7ef178c2c153e58856011c9f2431386260e5a9fac579069e064a9f9c31327e30c341e353ef898e145a9f6c6c70dc54fae3a4877883df07bc9bf53ad8d3610b425393aca7d3194c32a8026a7cf0d041e353e589ee113a9f1c4f509e217b29e9c67927a515ee2bd85eca60310b434c84a726014f8636387190d221c0a9efc69108b9228e46488a30c854f760fe822ca7b71a6c25193d98cf21b029ebc85b24894f5600e80dea7a7128c35d53d1869a08b29e7c0a3027d4f1621593c4a79b4eec37953cb820604f29a5d34b10a14f260e9816ea78b012c9e253c78d3a4c0a9e2c4ad08a14f0e21286930abe117a9e0d2cb10b54efe2ee84faa77b1a7c95385738cae1c422b7c5730ade17b29ddc6570ebd4cd6211866f0a9211022c5c42d094a4cd22c4c5890bb6162a9dcc54b08814ede2df84630b714ed607b813a914310ac45053b380ce023a1afc6a500d611c21aec35d0766)) (q (ReplayFast.packedGroup 6 0x561eac388d0ab63133c05055af8d020842aaac1532aa956b61e3830d029205b22b9c6510ae556ae2ff87a6ab53181c98b55a78e8e151aad1c8c124d9209605195a284f720ec412827a866f0e6c19b55a5a23e46ac340820eab27181c9d341d1ab264aac0e8430585aa081413d83a50609568e0a981d4ab431a7c388559f8be2168c311559d81964b0aacdc5ab0f2d56662d18554ab2f097c161827cab2b081418255938dc217fc3d455918bfe4c32ac7c4c709f5563638681030a2d562e30a8636ab13171c2aa558790fe1552abdc4cf2af556163e18642ab071bb43738660ab03235ca9a557f8c0a18d2abec0c50172009aabdc0f7014155e61758324aaef1ebc31c55758cfe5012ab9d28d0f4955c63ae955caa4717ec3cb95230f4920fe93987a689c720fc271556f819a04faaaec3d72ab955b63518228aad7181c0ec55699146216aab1c3e92ac5559e11a9146aacb088407d82b29107203c44148c590962312ab1c6072a3155862d18b1caabf1a04109555d860e20cc46887a48e5b1acc170872caab749fc3d0555987ba180c36987a6aaaf0f84a9855558e9e0c92aa9c0c903a955460378026aa231924a88554f8eaa1d5c61155478c0e551aaa6c8d510d6188aaa5c6ef019a0a42aa4c5fb2575551e3d593a6aa4f100ca93554582be402aaa1c1590399550693392baaa7f0ca4a9ec3bb051954ee1da828caa7317ec3aa87a4aa6f172427455358eaa49b2a99c87f0aa154c61fd841caa5f0fec15c552d8c0e521aa95c17906710bee17d827eaa53057c0e8552781fe494aa92c69d0451548e3e688d0835b545c0d65521807e023a41fc83f11a9547e342820eaa3b23443e6879aaa37234c43484e8aa3303240ed5517900e1ffaa8ac67f0516544e13286f2aa23195c379550f87f2497e1c5925eaa1b0124106550b8cf6083aa84c6072581541e107820d0c8a002c11555058c0e076aa81c67b28cf00fc108526b8956519a43dc06d24d515663f9887b0ab154060a38586845f01bc11754ff808a04fa557c54f155d2d860378b60a9fb011410854e180925382a7dc61d24d14f2602193c8a9f31a1c02694a6a9ef08ac15793dca60701cc98154f580921a1418f8212949328dc2318a48a9e7011c22654f18d0e013422954ef84d60f1aa76c6cf04d553ae0a58546a9d31a1c0269404a9cf15c42b685eca9cb0a041e354ad809a52b2450c04b114150662839418a9c720bc3ed54e18cf6537e18b8212a9bb19cc994545b8ce6516aa6dc2eb06b553660239462a9af19e425686c0a9ab1a6c25193aea9a71a6ca68c4a70d81533e1a38394a99b1aa411547df8d22015401581250fbe117242cc4730d811f7e42c8082850b0c4414247b98f721f7c05a54cb87ce0752a64c0650266022aa63c4b3007e4ecaa62c87f0b9d530e3428212a9830bac1ff835aa97f0f9494d54bd8cf612aca5dc69b0d8152e606684fea96f00fc03494aca96b19ec10854b38cf2162a2edc5db0c690a16142820ca96300fc14754ad8d3a19eca53d3dd0456084c1578210a94b1a1c109549d876a0a42a46c687042151be020844ca8d3019c0445401807e08329f0c61b27dd4f7e30d8582a267187c276450587ce18240ec44ff89fe17542825131806e5272897c6a9020608aa837c6ef0e6d3e6640c84c70ba21442117c2b10d4608ba14ac147052a4e2a5b0c2b1119103c60788f9894cf0fe420c48c3806a137431e48b18c4e1f5444a463d8a6a21dc43a92cb264e18f242fc05b27be0a74a0047fb85d60c8218ac6a704550c4e134866082ff0ae41dd8267004e05442ed85e30a2d03c6078806914ce11cc833831508aa016c5b0943b1ae235cc839869308ba217442f88b10ff6230c259869d278e41a411593dd28de40343c18297065a05fc83890751f9219dc18986bd045a417c39a906f27c241b2461c05b08e641ac4619069291a417ca52945096c30c5422a80f114ce418489784b320d21e443c58b60a25f418483587890f1e41cca349070a25717842f58512a2434f049ef506588aa14526dfc64f0de50c560788a6720ca44aca568dbd1b7e4484a1d91310f0244bc8998515045a0c5420a8396a24344843c4878f226244bca34c6a7282144d6367912d813209aa832d469294e4192895d135225a12cc8955135895212ac89a54ada95a299a461c8c320d552be5ba84dd2941529e53384ab20d551a607886ad118751a43c3943b20e51df61fe841c81e33e6482e9067291a529c5338473118612cc258905f20c641a402d924510c6208434a8299043e0cb442e87e901e203bc001885b25964cd480683350ef9230e82f823d20d503c646180f0a5a319ac04a803504e602d49689328a94f299ca539324a95b12a483448b987fa22e2461c1df1186087aa55c6970cea1cbc35e54a98c12521a3bed0730efa41c2a53c4ab20c9529631085b8a637136c98d54a3a6365286a39853496c32d8428a549fa48a4d1c299549d8a9610f2a4dc6750d795266a1e9412a92f201c92b5495875a076a5b0cb6120e5524e33f845296c32d84838434186820652a2bc747286527662d8859b13b1510e30284fa94cf299c0348091272f023c622c03b02752dd601a944296c31d0ca194a679f3241745ba9457272e4034922886310421a5402d8a6728ba2d841968c44955f19bc2204a67955e299c0bd8c45843e) (q (ReplayFast.packedGroup 6 0x32c445680411b0617642f580410a0600f401f82730cd613843818d3f1a9e1c945e182311a861a8ca444703807e1c0c04384b3140e392c08c812716c234ba381c703176e00fc0df8ae9005229dc0ac815b0886215c3e486b5040e370a381c03f007a1c0c34b93ae8e0706fc57483af077a0ca43818b9e915b17ac2ec8cab008200fc01e85031a2633cc1248d0f0d2e22b4b048bbf09664eba5dfcce91a02342c2a58bbc915b33a46798d01075e0ef44564a0ba9424ca2107ccf10bd61764280820f024609cc03c83af07820a445058aed827e281a505c4df04aa399a107c247041d21660df8ae90e07057c5de420f8e0601e47358273129a0ebc1e082910bd6070c2ec81c525de012433d850304a22164107823b1bb6350c6fb84e10a9e2ef242cc23b1bad1c0e128866d0d2e048c139894d0022004c1d783c105220edc5b0822b10b219ec381865727ad222e27092d090b32d8403c83af07820a442f585d90a0204e483384df140d1c0e5b086970026070c0e292ef0cf64d543818d2b1c4e138442c92d08e070ef42f393d115d919b64a6801100260ebc1e082910bd617841db85d9077a179c445866d056a1c0c123825504a233fc5058dcb1d1e2efc71a4cff877a179c6798d0f19fe2efe33d869d27a22efa505c5d90bd625342f085e711160f041db866d056a1c0c123825504a2282c28182b9075e0a44091960904e6040c5034d19915621549944bbf8cc22bb6107874c9417004400983bd0bce01340258cf31b8636d469f869d0cf24f446e386610e9a4ebca6a84731b7a1f7c833470387820edc33682b50bb217842f585e7111625340088013077a1c0c50584332c0609241228cd319821a7433c93d10cc21d34a6a851094171c0c6558273075e0f0414883b70cda0ae42f585d90a06331427081032c22281a381c3c1076e19b415c8103129a00fc68985d90bd6010428183af07820a441db866d056a36740df85e10bce1c0cb018d01049209147238e2728764f1c1958e531ace390c2c3856315da2efc0568a0a8e070f041db866d129a00fc68985d90bd60104281803d056a0a5c01483af05221c0c67984e1140e049c83347038e320914b048702915b3464194854f06062e82381c66b0d8e06fc57486e3114e22ac45688af10aa1f243818443040e1a24347815f27ba352c1a68d5aac2332ac0938ccaac07580c02680411969580e662803f1b71511609481231a0d385e1a593aa9b8f070c0e081a5033236d46b0834b031d19b66e38d710cda371c7358247049208ac34e8cd29bdf1844aef466d99e217642f5894d0082140c1d783c10522371c6ce8d1300821c643368db909c22e545e1829b1bde36b2336c041049208c433684e11c8e37cc6ed466d846219b401e87190d8e00a40df8ae90dc62f0c45687c91bde081c53b81591a85371e6e38d9c9be71a741154dc78bb217ac0e281c325de140c4a6803f00520ebc1e082911b8e32ac11d8cf704561a7412a8d0e9b8f1c641398dc709c219ac4398b95178622ac14d8855265237bc65c848d1bc537be115869d0e6d371e662823b1bb608ac34e82551c8d34d60fe94449a2734d4b018d129a6b09bc1398dc69a4b349414e82991be534962f585e10bb2179c692829b1a6925361d783c1052217ac2ec8def1c2e33ecb0885011b6209dc4a684df1c1558461d783c105225812b06c42d0a2558160e181c52c1937be6f783af07820a44b0285eb0bb21404b088cf7046208f467994b51a1d58460e181c504e62534b0484df25de378cb07c23120cd583610881fb0c96009ab05c3f1081525360e181c5129a253c0135609ac12137c26d8d00ac13341c2708e3eac0f392c2588e6b9cd608c41238cb89cd736b411d8cb49c97392c124823d1b59392e6e182311bd537be1d783c1052258140e181c51bde392c01381fb0462371a725c3af07820a4468985eb0bb210ac2818e4b2c0e39ac6e356078c960842b02c5eb038617640e281fd004e10ac32585032c0a344cb0382111b8d581e2158e4b1cd709bc4a784dd1cd558162ec85eb0856140cb0285d90bd610ac2818271129e581c68084db1a0d581e2159606ac0b192c215960504e6253cb03c4e109be38fab02c21119e5250e0e181c512862504013560384e233cab00c17703c553e6354807729f1083e18c820eabff02cc0e746e58dca1bac33055fd8bea4a443d355fb88c60444a4746cd8f3e1b342f655f983fe07f415955f78bee550aafac1830312009aaf9c5bf0b1157c613382b8abdf10ac21784faabdb100430e818b09d957ae3078c6eabd310040c381eaabcf17dcaed55e58bee576c9638626abc711a425a48a18d062284a0295e181a20772aefc1e72bbb2044313542d8c3650b428d55db87b202ac0e755d98c222dca78cc475091a3c62aebc0fd08da1452aeac6450c9e574e37d8736aba317ec3ae87a926725732ae7d4e70a25573629f85970aa957261d6954ca56f0f3415f95c886134adc18444d380e2163215dc5cd09a6154a15bc2bb076a0adaaa6c1030e1a0ae2986c5f32a9a4c32ae5c2bd2b93097c13e42158cf60852182c75707b61b6c3d188d111a620cc4138304ab8f032c0eb55c58f5618e2ae1c6a7045157062fa92baab7f097c160888cab7b1d7418355bb8a860542adcc46d2735565eacb8bf2ab6f01bc11355b5a8161452ad9c7550a7e) (ReplayFast.packedGroup 6 0x53323e4c47f28a11c0e6bd8d93047a35d237bc6f71ba609546f546f78476090c70943b7814e35ec67881190246348c0328cb0841f192c3268026814f083c1db8703014e52ac73340a7814e1bdc3818d7b0f92094c71693d1083e39d43c08e708f931c0c3368d7a8e07029c37b81fd19be1c0c4a087c908fe122c71d47c992821c0c37b83b70d4608ac14b8d7b19e2049c37f80a703fa337c10b87c91c762624346805b1ab51f260e281c30dee07f43e480271af60edc5b08cf1024e17ac2ec80a719be13f426e813b11cd1f266bd87030e4e083c37b80a703fa337c1db94ab19e2049ca5787c8995f52845ba49419af61c0c37b80a703fa070c0e2842d004e00fc1248d708f9300fc6624703841e1bdc2f585d9014e07f466f84fd076e52ac5b08d7b19e20f040e183af038a391c26e8035225610b4013803f007a0a2c6e18d5304de19cc3e48703176e122473e4917ac1a009a1dbc917014e1bdc0fe8d7b038607141db8e671a5e10b4013803f0cdb092483343b7814e1bdc0fe85eb038617840e283b7007e32ba1dbcd7b014e1bdc48b89410bd617640fe8cdf09fa0f041d783b7051634bca6682b919823314081866c998b391c1248db8995f009c656c42d0a2125061368cab128232ba655c03f2c0925060fe8cdf195a25042458d0f04de370a4a0c1fd19be32b40e181c519562504216802700523304093826f09ba370c89d94a2998333cc1248d0e922f17ac05386f7041e178433a869d122e1442657cd0704de419a656ccad1a01001e26e8006931b1cd435e495b82ba5742456cd71048a35fa37bc0a71af6083c4c686f71a5e392c33a88ad122f12ac36046f78dee35ec4c68cc51982245a4a0c5eb0bc217642f38d0504de517a48bc5eb0bc217642f3850d28be092472d46f7875e0f044c6828b1af6083c48b8d251c9617ac2f086f70e5e4c8c9e98512922f35ec65783b707820acc66283af131a0a2c10785eb037e17846678941122e09bc0598dbd12b64c8c28b8e271c95333e0538ccf19bf070c0e2842b0082009a667cd7b07820ebc4c6828b041e17ac2f085d909fa392c37b8516995f26346578d7a998b11544c68d7b1a5e392c660c20f075e0f044c6828b014e19d445686f70e5e4d4c9914caf99ee08c46794cad84de36e24c6cd8b038a070c97785eb0bb213f40fd80a7007e009c6568d7b19e207140e181fb007e009c9778d8309ba11d44c68d75047a08e46c98d7f096653846c78d3d0a962682656c42d1b0d32ae22a8d2e816b1cbc379400788ea00d429a88c310ee001c3f080b49493040c09c4a3d8cea1b2439786f4814f35ec6a88a3d014e292410749899c9e26246964a498bd61784a55851093132d846ed443d8e3e14d2053c5eb038606fc2ec81c50382343c6698e671cb600aca228481084a01545248cab04de370c0fd92ef09fa12e47238b1b1312263405380270092354c21e87d9010608ec12881991bd6380c718443da5961ef40ab843c9957343c6698e671cb651145248055090200ac2f581c3037e17640e282471b8607ec97784fd0972391c58d8bb7131a009c02482091aa630840ac815f01064d2c21e4a498386071426e8e4725de091c6e14a3d9aa2364c10794ab041e19d40e281c3085a32b40fe802700521aa46bd85eb078217841db85d90bce4f6c27e8cc125925334a6993d10572161c44e912f147a511452486bd0e6a39e2524c4731956393c7218e531ace1c7c2b18a490e6a395a655ccab1a1613745204cab88e632ac68e8e9d1ada137438f8051034214d4a718082995711cc52084dd1a2e33b438f856314921cd46904a3d8bc2179c2c385eb0bb213f46558ccb198a32bcb088ccf19be13742b18a3c998335ec1078cc11bae1cd41288e389baf32b4354949b041d33061078675195a1aa466086bc99b30edc1de9301275a0d6a660c73519c532b66eb8cb9199632ac711820f0cea35ec2f583c103860edc2ec81c5047239ac66092ef29c2534c27e8cc5195a333c26e854b29560ad466c829b17e9375e1078e230cea35ec2f581c30bb20714a22823b04a239ac67b8de31bae4bbca7094d309fa376c6a18de709ba152c09f8a3a9c4f1cbc9e94e239aa235ec669823b1bd5385e1288e309c07385c6b44dc78d3a1af2517cdc71b9628141618a2e9b970afc1668a0c9b8f280450c82d9142536d632786ba9ab70254a014d519af609546584d4f8ec2352e32b86fa9a7f0c6437e4d2f8bd61784288485f812a046442f4d2b838606fc02481689a271b249aa4907846e36c2481c1c3038a380c67f8d470a9606744838903004d33fe0e181bf02d133a60e181c10aee06425dfc2090515014e02a805300a2381c6e992c91ac92e5612b824f1bfe537c6d8494d838607149f4481d903a1af2456c5eb0bc2216634b869b0a21215e32786fa903b1cd4711420f841e35ea3e4c47310b22074994466d824e1374503420f9b3225341d783c1052217ac2ec866d041e22b413987c910ae01042818bbf010e2e5471f9609024e281a5cac27309c2281c16382e1172a1c345e14bbf8bb2010401e85eb0a0622b41398bbf09c22edc5de8ce91aa212246a74ce98a96363a5dfc0411b05215e1d783c105222534336820f10ae22b2576c095023202d242bc273075e0f0414885eb0bb2140466584df024e2bb23e4c3af07820a444a6866d041e)))) (q (q (ReplayFast.packedGroup 6 0x18240ee54dd82c6009aa6ac5e30a21533615a946b0571132626484cb04d533de2ec85eb19ee1402a51c1d928be076a189d29d06260f1aa48c04529695236022938ea7d30fbc9f45489908652169338d0aa8ef01bc9e8546b80de4f72a2fc04301b5516e1f3945583b60764021937aa8a34a3c20743a385ae0e8aa22c219058e41daa01d3111ec2425408d8f9ca7d30fb45ef53d785de0f1a9eac42b085a12d29e6c29306514f261e3929d04ca1982656c42f195949fe1f2927e915f082c1474701915e1c029afd265080d4d4e0238452a69700740ca53238ebe4412977ced120ee4ba60348226a5b3027413552d19b520aba93fc28d23d30c2c1e351d785964bda89dc61303cd44be1f881e69d3b0fa406a8290911b05d40f043a387a2564444688d70746212c2064e8f88020f1a73ecc731ccf0f4416e8e671ceb0e142074e7182f6184c0f24e6b8db2149c93f8e5a9ccf210c93395391941396e36c95aa9caf180caed4e5384c24972727cde7042200fc25e4e4ba4f6180c95595da85270eec14948a38ea6228a723c7050e121982721c3e703b138fe30d851691870f94105826105191c2e23185888e0f1c1c38586608fd311d446147c989221fa22e2c1210f910aee2e282ba9c770f44afe4e398be2566271ac47f28ed1be600686f891431a0c4504d93898e364a68ec60f1a39372e1658dca92b70f5c4ad4e318c265802445c11911150c161bf83049c5b0f54aa147df89021f7a1a0c077225d00ce019945a85d305341a041f98b5a51520dec1f905d105160de8144898b109c26247c1884e1f026edc3d91bb5389e30b93ee9ab7185c6ad4d0587ba341270bc605286d384e01c94dc8c831a7c3204ce980ea33a2557c037155d383e033938a9c0f0fa4a8c4e038cf6084a142c045050937fe1fe92529bd747a43c087890f0e475a436c1bf10d907ce30f81f2996b1a0c65a4d01885a34026f3c04d2919378e2589490914b01dc45248cd809a23326efc5f30a4618a26edc6012bfd375e300840b251e57fa6e9c5f707aa16c431392c72bed374697592790515370e1ee8603100e499c0e6955524d936f62fd815b07ba0732450c44b0c1222826dcc5fd2bb513ce30084f283e7100c08881f29b63462c0d090349b2751ac27e4d6d80ca0ada6b4c3e5037e032415785d703b9359e0ba92549acb183c2fb86269ac70e1c2074d61831652126adc6050c6505c60b881e49aa70ed46a8c3a90519351e1b5840e9a87184c0bb81e49a6316743154d2f81c6079a696c6191a4b1eac31b4d238c3e348608092689a3b16449414d17856a0ae404b95509a1f0f94a9e83229a170f44a9c4d058c06073a277c4ef0a2d33fe025957499f718240ed4cdfa9d213fa669c7d303cd13ce05681ce89df4dfc0388510867b13bc27985ec86770cf41d0833a997b010c0e993d5279132e63408287042132d60258452995700e43398440972b019c97847dd838607143ee4a1d8cfa4f3237bd2cb0ded241e0328906939f360c6c784771b0d26260ba8d5c915b006c9af48598e5e1c4240ec6f301a61bd23f4c1a725d11f863f089cf02b6279a3f0c15f02ba271a3eec1fb008a009a3edc67f008e13dc22946f78cce4ca2320c6c90e621c4228dd2d90f4d0ef696287a680a73664015c81d19561bdc50e8289014e01dc40e8cab143a0a2405386f700de32ac2f585e10a361b2440e83bd0bce1bdc35188592606014c12a82471cb634c46b48dc3084a015408e86810512029c687801b001600ac04a93550426084418b831904da354c3a68199028250ac14b80ef0fce1fa43f087bd10ba1f6c57686411a0a020c2688e4708e64baa029c81d10b226246b28e071c26014c127868d1b621174340828910c6029c1db8cfb0fba002c0158083172a06646a3485990b2095c12a8dfe90b3385c709481d8bd6178442c8cb5103a0a24053800b296a19d445686bd0d821bbca788467096d32d633a85eb0bc252ac36084a70a210a260228288903b22b44e8869d103a2634671481d915a274440e869d1ba2263633a898c903b1a7433a8247103927467358dd31b6208d465e494d93a225346694cab915a32c250ecd71049e364a4e8c9d11bd608d46e149d18486093c6d6494d997208dc65a49038cfe112a144c68105120842456c94d1aea01a44818d7b014e32ac456494d920635fc11c8d7a920f04cc05349038bd61784481890700ca01a403580671ac6359411e8a1c920f240c0e181c1014e00ec047894d1956241c6ae8191031e0d3c4e84907920e4c0c6b08d65049235a2655c289195528766b494ab0a3527462f085e7095612cc2c149178cea534a481c903001600ec053420f83860714107490393a2337c68581730bc2179c0478089014e04cc48b8907095612cc2c28cff143a03c411889031c1d245e2f581c30bc207140fe891699bf342c4e8808f19be07f468b49d18bd617844e849079c96241a68bc4b12c0e241e70989071ba5342e2f585e10d02084414489d1014d28762f385e102e616146f38ddf1bb6350c2b0854b033a2af2501ca0301662872683c3c1075e06fc0e280d901ba01141464d0588f61172680c1c3038a07f403b802699ef17ac0df85d9038a037406b8cf3808e13ea678c0e30a2533b6039834b044d333e0928cf0998b180c1ee87a69983499420549899c26121c703494180ee) (q (ReplayFast.packedGroup 6 0x25d64ba8814970b399c5c28c72ad774e34a2e527587ba49d2603c4650a292e160d68b850826303c16390a2970b06b41fc8c0707fa4ba45c24c07835a0fe46038c58ad6f1bbc39c56afab064c463688660a01b131cb534c07a88a303a5b2c7ad01252d4e29f8170835b06b473e42259e9a092477841ad96a6301c0d68261022a4c44112869d16ca2b3403e8cb120194c461f281ad16a610741c58261177e533293bc5d71c8540367688cb31dba49dc124830b1d992d961f28faf16c93c0603e83711e35301e1f2841d035a4ad45dfc70d0f592dbe7808f15047a3d325b2cbbf01112d4e95081ac94db0bac1ab41ad9cce2dbc0d68c73042e0e2c97482272b6e01ccb408c07058e4bbc7ce80e700fa29b24bac801036906b60d68e7c92bf235c3d448b785060f1a0d6cb6f071606b44af8975116e2d945ef8a8b16a605d4808900f0462403245bc067103622dc545497592be0f941c5830b12ea2d945ef8a8b16a601f40ba90111aba357c75e83c700ca0a049884b65858e206c0328f9d01ce51145b2497580ce206c54596af00fa32c24afc3e5071604544af89752d6e0a2c9899402ad6f04547d7881b180f2f7c5458b5300fa05d475e497587ca0e2c4af811504120c2c044881b17be2a2c5a989892d5d257e08a92e52756063c04481c310362a2cb5788b780fa3b3c76882311d9906b60d6881d8c3e07ba40dd445058e22dc54f41ef89da01b493441ad83822dbc1c5895f07ca045440e81ad10363ec4b5c8975253a0f1c9b2816303aa07bc13196b9022a0f947d8895f2d6e57d45458c070b7201f42cf8edaad730f940b280cf03a95ade08a83e52d6e3ec60448faf007a075240dc3e516de04541048317011207544ba94e4835b44cc5b7836302e6206c5458af900fa06b40ad8c0090373ec45b7838b10365ade16396b5a0ee3b44b59c23520bd206e13682f9022a02440448473001e00a4020819508c60b1c103d07720be424484992450ce6216c40d82069f6320741f281c1022a08240448fb12d5d5ac683b8f9d053e4272b57ca8b00fa32cc76883c705023a9c0938ed89f6304541048089103a07041f28975078e0a0416387f79da21fdc7b049759afa32cc0948d8c903b2dbc1c583e5083a045410083bb05da0c2c146828b103a07be0e081ef03d520764af81950c3a49a404b881c92bf257ca228974903b009c7d886450c9e20748b8c73526493ec64c693249f5f00ec0444ead84ae330c1298cd484af32fc70082571c292e164a08217045255b4ae182272b6e1a740398c0f058e3ab40738b65285a0dcc5c2876f22e13ab67568faf04ae3ec2b56c067031d5aae7008dd5047e32fab54d31326fe0a42b53c4632d4b186c28856a187760a2a5b7ce6716dd59ae0948fa296df5a841f2841717d20454163908f2d4a0bacb35835b0d4e08ac03795e91f3a039c5b7566ba11e5a94175807304561a7484c82572cd55a9610b822925de1a7412b9098ad430f9420b96a117d15a8e01d808aad430f9420b8115058e51148479077187e08fc17583572cd759ac768569f8ebe0ca2b2bc61b2cad5a6e032969b01115a7634c8778ab030f7493a880f2b015a6e006811288233414208812aad335a64125823f20b95a6676782331d995a5eb4b8241047e3b72b4bd08304ae3b3ab4ac6490d7906b61ee81ad24e90c3e18783c6ad2720dc402566b87ca019c04482092cd55a4610c83711de941568ed9055033e3d22b47c06703295a3601d828a9a1f082c687568b90fa1ffab44c00f03295a1e1fe8416ad0b0ae415986a32d0701a49ee5681844e56dc03981eaa33b46748cc8715233536d633a8db50de559fe9d59468a5c30984970567d880649da461c6ed11854b8620192e0acf7033c14552838b2e4a0ab3cc175067159de2ff84df0f4d59d6a15956d25aa089cadb967380e650b2b38c0d52c0559be9f28584acdb0fb41b6840aacd700f4190566987760ca2b33c7b1214559961e887a4acc71ec46d556619082103a970c70d25c1597e1d982ed2cbb4e34934565b8f6a42da149c3e505260c82b2cc6ef051d09a613486d0acaf53542c2565588c612da197c0e7065d594eb0b84f2aca302ac7b041c982a607340e485fd01562f1ab27d3db09fd59361e784f2ac971edc851564988c61452b22c61f0e1a59125e6cbcd1669591e421840cac8b04449f7564384025552b20c223256958fe27091b2ac7b4aac682563b8f3e09941e3432f8376498c414832f107558e65e98e57167958de1e894890819538e06a94e2979b395c5e656359732395c57c538d821a4e32b19c6030f4d58c61fb81e6ac5f499c3d3541b821e506ab16c1c305da49daafec10b2bf9548e3aa85ab2a4557860b295e09f5f3ebcadb9142ac57039c1fb913aac534aac9365627a56e5896413880aac474a74330562184124d9ab0fd37f00164deab0ec75f0645586e3af8324ac33058c0b28026ac2f4a3c2065615a4ca1032b09c3f1070e33046a156118d0a1d7ab06d26503cd5826afa84ecac0f12a428956038c1250dab00c21906d6450aaffc3bb075a0c8aafec105004d57462769289032956ae19183252b3701241085599900621225e0c6db17811b4626686d0aaab0bb4013555187ca49dc94e82ef0cc10cbe150832f03c1550e72b880f11ae54d46334d6d80d235b2a9ec7552b35546626384eea9c7) (ReplayFast.packedGroup 6 0x5d1eb9092ab2a915d161bc928f1c595d0e0b5815b1f995d0601d80d8ae7f1914388573d87fa5cee1f0841cae23180cb88573987da3162b9bc17703615cd63a18778ae671a6c330573182b2057c55f54fd82d63f2a951d4fd101120d6951884305570dec20542078556081a401c80310695cbe1f8840cae5b1a04b92572b84420acab94c28d2e4f01147015725807e084ab88d711252956f60af95bcae471a74a35572187aa17f40af81ccaae3180c0af9570ae3f0fb420552a987ba180c40392672551059e01e8166ae3b5b049558e5a9ce30fd473856298eaa58a2954cd0525521e9ab8dc80703995c6602694a4ae2f19dc3b05715814613fab89c3fb08315c4646a87d11c595c3600780170111257e30183dd12be3412b83c04529855b762ee84fcadaf01140218320ad7f15bc84b568998b259fe3b78ca4aca3047c76851ed9cfa5a2406d4e7d802a002c06d4c578ef647b25d4c0210026035a0d6c6b708ca12e204cc09925ae06b2558c4731c2506b673e950f035909d613a85b30b5631f213acabf0b4e2ac20d6c275035a2f4cb3382d718e509d6b6b8363035a09d4b3f8ba918ae2a7c62783db19e71accb83953884eb0f7c04c81ad022a2f4cb6e967f04ea3b446798fb100d20194b5f4cf384ea3b4408a8b0d19e65942b3fc1ad2dba2e2c566811502ea01f4808967f1da15b5eb8681ad2dae2ea461f82d72ccd5b5e0d6970d17a631cc56682d72dad5c3e3d890b6ae1b0264b85c3df26c55c2638693eeae0f16ac3aa951c99271b8464956eb8c3a118c088939aadbf19ec33b8326acdf118c30d966eab6b56d415b56dd85a62f4a13ec6db04f95b660ff81fd056935e6a0d8d78ad9b150c0c74f7da2d6445413b8f7cad030c84b7e821084ff4e5413f54ed8cea1af4a22c64f0de94f5e0c38181004d206e40d8073056536e61dd82b89af30adcaf88221004d2f363ce93d6964f010c022832690375b3415c41c98d464f7204cc1ad03925b7404c838b2ccd10fe76e8ecf046e3b32197c5d5099e528a04cc1ad2dba02641ef9666813306b4b6e80992ccd081e04e94ec813302640d681c92dba0cbc1fe8b270ba207bc113820700f2206a103c099065e06b40e496dd164e17447b082f907fa07bc11384ed022a107476887ad012251a43898473001e00a401f8041032a417c84884630ce64254103843f09ba51cc2984b279ec2076c5938bcd015601f452e4b2783b60ff47b08363022a3b448999469008236e4a228819164d0cbe0d6832f17a602bc64a92c32dbd02660d696dd01460cbc04c96670ba206b4b6e811507fa5a040f78227103502660d696dd0132599a679cfaf0076005406b409981460cbc0d696dd0132390c0b2816307fa07046be929d2cb92f3603e8a7a81330454051832f07fa5a040d696dd1da2026413ac07d153d02660d681c92dba0454051832f07fa5a047688c0f288a097c20e87ad038235f494e96eb01320c2c82f82750e6a093c84c4275835a0724b6e830b20be0b946bc8d7d022a037484d8cf30c3a09d43bd883b214220143b78bcc813306b4b6e8d7d022a0f1c04c80d70016089c9375681a266019c7d7544587fa2ea4b40944499e7070494384c719e61ea2197c1ad2dba303c5e98acd04be0f6c19755178b563262593c0ab164d36e657c8b991516300403e815b1b72545cb6c55e18c120f9caf057058e864acc3af552b8ede54aab81c5430bd9597630f92872cb95c061e6840cadf72054a7ec801036153761f381bf0c1221b437c94dd1c85399eb7e94fd06410a8619882a083935bec3d88e6707f207241f38416adff499ca9c5585919654e2197c32f1715399eac28e67211d5bf6190868506495bee0498e7cacbf1dac2c647a98c3e597a13ec3db04fa4e543d44e8f85d63a3ab74d2631c612d4e309859716a55b9619186812b555b8e1ed9538ac4b17ec3d05585858e303a197c0e72dc20cbc3f5807d0255203601e8168843b589413e41c9967a180c0e48c0f101a5b8a10dc21d04365612b43c06d031d58e61c4807d036d58d60328088aa87011c9c741c9835a0724aa18bb084f30fcc41d41c987be58d4b4396e5035a5b84b7183d90582097c0e482eb2c71072605583d9035a0c8c192820304f20722b1cd6e92c7158d60d69635101e235ca9a8c00adf349cc20656f7a6fe002c9c756f5a4e649b2b79c4db1c255bc61fe9268addf056cac056ed871206d2b75c3f318b15ba64028b8b065f0cbc62c56e78d4e1de2b72c74f2dc62cf4b14d6291cad5b8e0d68bd284f3589413c5147849a451a4afc80f12bd5b861fb8b8aa9df17a404f84cd29dd5b7e59e80ab17a55a5eb4b8ed320f2090c85656dd858e0b4c5cc56db82e606c2b6cca8b180216ac0db56d786da423ab6ac87d0aa94a3e947840aada31dbc29f81718c2605c2ab3d517036d44662fe96d0a20f4dfc00593669dcf3b9c88c95671e193b9e7738243049e441ab69c5fd079e5b460ad81ccad9f019403482b2ad9b1c3c9ee82b2ad970b741638be8ad9354ec20c481b9da2206c03e8a8a9de73c548a68235223d22de1f2830b116d3b9e77382371de55b1e0ad95ccad8b114ca788047051559ee1f282092cf55a561f282092d19399e1b98389153d2e1634c96950ef106b673381ad170a0fec63956c3817a0282b60c3dd09e55afe38682b6ad7b094412a823b229d))) (q (ReplayFast.packedGroup 6 0x3a9c77c950f28d63d3a224c5a3193909a6bf58621001609a41f2820929ee12e425d80470892012c14583bb26260ca4190861f0a22178c2dc8737283e1d7c2c6865126064c92a7bc26904120f94bf597cf00161cd435b828f051a034c1e083c329ee5ff4bffc9ef13be5bbc52357fdaba65fee59597f995765fdeb778c8eaba71494153d06720fe08d476c42698c425fac13484b90976111c22495d3099a5a9c2dc42698c425fac008800b00261cd435b86b92fee09a433082ef0f620f7c1fd97f9095a011c025804d014e0ca45e68745259e0a9c9d48ea71e9d5fe631097eb0e6a1adc35c97f704d21ec41fd83df2f9e004c0088661022212dca87841727560d8c2dc861b2d4e1504263858d01ba1dac3fb89ef13be291c1ee9522afef004400997dd0382187c28892510cc20bbc3d883df07fa53babe7d37302ca390a8a2c3e702ca011c0ea47f7af9e1fda88bd117228a08d478557f58bee17c44f557f382d25a02885d75d0cc1352e3248d4a9df318843d84a0b89b619ac5054eeba2163be41188eeaa217091c11d910aafe33a9cbd957ef8c1213eabf6c3e7037e01c421681d503b60c342eb83c7253a0274b0c57eb8c424edc23186211d4e1ec4a87940b2f655ba63088def0c4e0fd44498c552dd22a82bf4c3d12c155f9e1fb97ac95a302b456857e5adae037a063c0c7004d5f8e84c90770482423aaeec64d0cb61beaa33c68128cd215e322885683c71844aee81e2afc34264768824320ed0476b28811d02423b62befc9f105a25ee2beec00d0016044a9e4c3e527915a66b4c8ed320c2091c84757db86524c54b4f563fac7e473abecc807039d26462d685a3132155862d69560a417482c90e84871e755f5e65a8322aa7f0f94a9f53f7a7ee144273ac2c51ce95f561d983a906514d4e01e8328a3d304fc9a984b69e9f425c840823120d12d7e1c28b5e823f41e411d8ed2822f3d3c08f81171ed13a9e2d891e8822f045c76c411f8236047c75357d380d600fc0464fa3902207927a7cfa31e9e049475556519f3a594484a57ad8c2257740f24ad9815e02ac56c51e98b365eb2188c31123d15f46341875ea79b0f94023804b27995f3ebe78f6902463b62be7c12702523a9ab27d64f0e6d59869319660af9b1984b6c974eacd34db4147828d008659a2ab4d4f1065119a684d9077213e427484984250d2249140fb86c70cd255a2a26c67b289929b6036806f14d95f2e119905eaf4f17d4b324a05af4e2812aaad29d2aaa0f1a843c29d0532421abe4d273081d5f1e4ec84631427168c2d68a34940b28145c882d314255e9e16e97a6af8b1944322875eac3b07ec100961caf871bbcb384a698b62168c53456f987a25be4b3257c18d6a1e6a4fbc9f705ba5f024fbc9f3058a27dabe0c2c7169933ee0658cfaac3b197c326961caf7f342c1e89290af7b3dfc13b9116af7718441f88cd2af732d0c16989f68caf0f9c0df865725b22f32552c5b115492e4e5c985af14e55ede1fb8dee96bf0dcc5af57b5819204fabd9d0811db608ec84b569f84225a7a552c5a315495ec630883f12bbd5ebe19287432c355eb62d18abcaf5740dc78581991fc95ea6435862aaf4f0b141688a009b6336c478456fd8b621e62b0dd6fd2c35288e1ba8a22af4b0f6c5c8534b802a4d2a502c2c7057a2812bd1c3e7032a47b40b181d4af43174c3a647658cba192c3b2579f8802348abcbc3f117155cc60bb859f07ee5e5a36ec3f71a850f4e15e979e84f730e4b9883e31cd632a45268d212b3a2e2c64a95310376303c1fb97a32f42303c62c82e705922f4c10283d304be1b7413d57a387c65d92bd0c0c903aa4b4c1da828b2abf0a44024955eaf3f097c151579d8726024ab98d73118715d961fc841ca70f4cbc34b9386ac670f7440392671a0a58cc0519764af37167cbccc1772f2f5bec6a14d218c3e0ff46905795a74254340ea5793878e0cfc159579182ee25d241cc3f510715e3e1ba81b4af1b1a143b057638eae5d8aba7d7692e9e1982bc5d77b2d0d5e26390919685ef0d4c17b5787807e0222bbdc01d002e044aba7c8ad0042044a17bc14d0e920bdaa94c3d50bfa54a2996d2732659582630e9608ab4b552465054e387d2538a735d5a52e9e32a404c8c3907ae0b843598e6b2ef5569665482e1013230e45e982052b4a32a2bc2c24322995cc60b597311fb15e0e03992e4af030ff48995731ae965cc452e574b82b25d2a5e8c20517a1569636d95a4aeff081482f577d9ec64e84830577ba4b63252183c3cb060d062e0c581f2aef30f443d35777808e4dea998c6a526615dd63b9858cacf31bf48824839902a20e4b3c57738bfe4aea3bec3e30ef93a763778e9cacf30b9c1b396789007200c1834c9386ce0c1a5e0cc930db22f02649cc9317a15dc630f81bf253a182443684c72cbb4a24b2e483587aa20d2bb7c14f0bd95db60af8fd4aed71a043795769803e0064089433986ce0ce2bb3c6fd213d5d96369828ea57b4af471657638eaa30c2b8ec3dd2e395d8695488428e971d2c2a182f6a8831744a20575f87fe4ad2baec5450e995d6e7b190a9024e423abacc6032e895d5e7d6812121c95d568518fad023a3b92ba9c01d001e0362ba8c01d01b155763ae85fb02ba5572ba7cb3d013230e4ba38ca0ae9b118c25d565385960f3cb29574b82ba2cbaba4c3d71cb5) (q (ReplayFast.packedGroup 6 0x474b358eaa8cd319a422642658cc20994b57510ba3de3ca4bef8f449e031914238432f865e144a747c2c117692e4e1d983a90645274e30f809f0c4249a41fe87b0861b007400780da821b13847b4409f861a027c38287090e1a1ccc3988ef9021a5972287c14b02d104365c983e50a1e1434284862108260e2c117810d2ef65f74bc581691d1e3c042df89d32216284c10587030fee5d3c1408bcc9e030f94b27862109764e0c2dc879d0a821634b8297ff2a7e1c0c3fb828106213a3ebee8f00821b0e2c1f2964f0c420434276948d2cd216fcb4f8e8f26495a7e01297eb032959a608381c1097612e49c185b90856111c3ce818330055236310948d06324c925c9cb932cbb2d84b4b4b93837e104c1c58b93045e4c92b27c1fb301552360e09621291a182c1da83c303fe0824b2e562187ca0a34b108290a91b0f94b34430d861a027c3998ef92a1e08bcb4b5383897210ac2228660861b0c3404f82070e0a1c2428685090e1a1ccc3988ef907be104c1c5822f270633dc5e6974f291a5bdcb2784fea91b1884bf78de7088a516e2df969ea707587c3fb938330094fc6a7884b8a70706fca2d81d50bae4fc2186c10d020e070404f82070a1e143428487330e62188477c83df08260e2c2768bcd045e4a9c18696a5270616fca46969fa216601a9c1c4b90856111c22293832c865a7ab52d7ef2c9f379c992430d8c420c3406e87f7264a53c418884b90b7e284cb66430da9465e8c2e985d70b060f1c2df830d09725ddc0ea42699dce0c4470a8cbf0486375212bc26904ad58ee2fa8bf32f6e2dda8adc5df0bd2144258dc5250a562c6a885c1f922b64c92747c20b1d1d3ab624991f49d1f0f9408381c103f6082418583192bea4e34b1d877b221528d60e08e8e93234dccaf742699d5a094412a8e32813f28d41f282691df22644b27809f021e5f32b27d06f0dde131c30f8107021a0ff42768cad0a225a94069964eaf9b41bc37784c72fba5aa4be6807126e55fae218865d0ca61de42c14b9387ca0c2c18b8e4303aa175ca72499184d2264404f806d00e22e4c2c7965703f12e4e4c8809f04d201bcc08409f946a3be4a8783e504d2188404f810925420fec95a96d9281651ac2df93730ca6456c0fc89d313b358640ec409f946a4c4c77c950f07ca09a431096a926fe044c39a95b70fee029c145809f13b25a5c20988b70b7e33445c98e10932328d477c950f04d2187c088810707fa32b427695b7302226440fc8a132fe657d43fb82090086011c83397eb048e3b62c08c6210b7e5ecab52c89d0d3657d432686c0a5ff5a9497f580f8862197432987790b1960361e781cea3df47bc8ff847b2425602e0ff828cafe75fcc50957df88f23cca8f7c487092647babdcd7b905ba5f7ac04c6810df55236a7497ef291a13fac03cedb21ce090c8404b27964e4deac02c9ef1482283cc00cddb101e235cac856a58a56149463d49d9af8e5a944ec54d5a9aa1632bf9c52b0a4a168c63b57eda5d6112c3df8683064d5b367088cd104aa39fa51aca350c425b343d883df082e0ecc1fe83fb2fba5decbf954cd8f620f7ca6656cd946a188413483e72d9a578426386092f9a076c39b82890f62543c20b83fb2b6e4c92b66c3e7299b1ec420b83b3299a1cdc9dd96e4ab57240c39b53bb8cfa4eec37d54cda8ee1b04ad586510ebd51de33b867b06454bfe51c851d1481456e30d806f28ee59d42c1858902225b325c9c23b04aa456a51aca350c36188413485bf25fe2e4c28885e3098e160c06e94770fee284cbd94b93a5fe28d477c838b08260f7c134846b281618842df97b32f8e1fdc9c780470086011499293af06520eeca6697eb058e0b4c5c957eb9f963b443e49090a5ff28d430d8ef907be4bfc28884c7065d4bfe77c84132fda025c1c5940b146a11ac038861b195a0f7c31082690b7e5ecc4c897c72c32390c304937b008a4c949d796b506520b1c16983bb299a2e4a51ac26903f24bfcbf589d38c4216fc86c90971db64334094848113de28d4b7789d2afd707e431085bf00e2227445297dba12e574e840823d21cd4bfe77c826903f2104c1ef86210b7e06fcae9937303b6390c04b8317061a528c26385110bbe187c1e392ff1e9d5f3639a946309f5574e0df842d0a0e142c038889d08e25fb439b86550c8a215c04b84f905125864af096432fb555460258326a9ef2ccc2d28a60a927056c0d8541f941e286c15f8a30a79b0fe41fd92d48cd301349e64269afd609a4a0f866909721cdc83794928cd33be4a0f83e504d25fac9b987350d6e19a4a87946b29ee0ed4148809701b2131cb5384fb095a5fc2a7bc6212a1e51ac1f29373082e3c0426385010a225a9c2ef85e10b723a9c93f82811e9d3c069b394f68e7f2984ac08ac28cd31ae435b87351df2507c13497eb26e611cc0718621037e59c422985f5096e163c2dc861b2d4e32b492885e9099e390ca878163300619a41f584131bde3c044ff4669aa1e51ac2fa83e501c6105caa897cd06360c5c39f86693002574c1638bfcb0070f9408683fd26ca5552c00ca1b2f6e27fabfec3f717c53c065388b7d16d2149478057cf9bde24faa0fc269283e4e3ca7bc7f72ffd375e1ec8dd6a83f09a4bf593730c420f9ca0f84bb03b64dec80685b8a83f0f9c13497eb26e6188435b94b503b64dec26396a70b72) (ReplayFast.packedGroup 6 0x20fcb8047298e521f3c44c4eeb8816222431542ab87960aaa755c60f0b36189a733d5490eba561a71fc3d50399345e0378df2932f38fc28a41f983f23be22e2c05b0b891be60df86f88ff319dc6e3473f87aa57da17ac2f52eb91b461e080530da60ebc148417fabf205fa31ed6d91a2d166630d95ce8a3711d431e429580da0a52135c4230ff109962fa851a83f307e4132809f1a425674a878413027e04f4bda80b70186040c07e95b704d61ccc89a850d0b321b4425c842b26de114c326864e8da31664310945a8b3306fc18b9277062109ae09f97b5016e030c09e80fd0da2040c32b95b707ce06fc3108737292209ac2cc86b908a647a43af9655085a3a9c327929d1dd638422ccc5990c9a195436045998b3217449b98cad0d364ebc327459987ce390c4ec85990e07192c360426b8b724edc2df861b04d6456c92886b9195a588a368c2892bba4eec733864f87ce5864b2183288bc34edc9b0431f879e5f7a0fccef904ca027c1ef8d210716104c09f813d01fa1cfc32786d10b1e099404f87330e6a593c0fc86b70d72178414683bb07820f0caef858f2afa4f242a28ea708c64ea4b4f973525c654fa0fcd64f0b1e0c7c0fc89970c92192c32286770c361de4abe953f0a865402368c09f027a040cadb813f0e0609922f0c2810bc21b442ef879d195a19824cbc67b0bc21b0434d915a8c9f027c13285f5071604f408180e31a42193ca6a963a8bc30c2c14083c70bc232b43ee4703a64a1c0cbf08281062232cc12a8d948e7f3aac4cb873304ca0e2c04f813d020656dc39f84c723de5a9c75351ef8b1e47ba39fc58f013e04fc09e80f701be011c39f9310a22f3bac88b4eab813e09941c5813d020656dc09f89972922274439a873301ee03f407180a3082634841ef97b3286a186c656826b1d561ae4a7796a6a9ab37bc1fb83f517c5193e57197b715f909ae30d8cad0c9e1a6ca6a826b22b64eacaaa5435a86a17d444a96e9100e2d2cbf98ae2932f09941c5809f027a040cadb80f701fa04fc20983df132e1cdc89a93250616379c0229605078e037c2eb958ea6c312e42df499785124c92285c1010279099604f82650e661c24386936104565a5a132c09f0a165ed431087b1013e142c1f295510e6a593c687899701fa5fac20b83b504ca03341f29581063d577e215842d096d56062c796c50e7f5954753431f8b1e1b040fc86530d361a6430d96572afa053c2c142658a16554439a83e5013e265cbf58417076a0a341f583b30bea543c07e81031be6593c68780e31a425f3caef957d0d6e09941f2831f064a054c39f966b15c656045c1566b83c637bc0ba97fc863f151418f815102e6078cb2ecae32c7729c4b0ed6ef1705577e68786c12c76577c0f196e902e65352aefca7101022da4b488b56aaa3027c4cb81032a1e56dcb4b4d0f8cee343aa66c9652f6e24fa285c50b0e66027cb2e813ca7ef15dcb35531d8c364fda93cd55101bd442e1f783ed17c5142e2858ef89ccf192c32c86fa8b33194c32a96188a17027c1ef899701fa03dc2cc86d300a6399c21685070a1604fc20b83b32dae5a04b72867d221613e498e510babba5864bf24e678b321cd404f89970206038c6908e670c4212ec09f9279299a131c288861b03f2442cb1d4f299e52122c7a24599813e265c73385992bbe118c1a097f0abbf16641ef8e67082e4f348f7d3112f65166604f8737132e03f40818e670b32131c288861b1be65fc22ccc73707be399c2cc86b70d7212dc2158de723de5f5a2ccc09f26e6265c07b80fd01c634841ef8e672fd6105ca8783b307d65b5cbf28e4302c64b8cb0e85f5004e595c2cc95dead9b0f6c3d25551803a05a2733ce670e6a18849db85bf0b7212e4b5384c72aa1399e31087b10c424edc1ef809f132e03dc07e81010c424dccbf584172a1e0ecc73396d70b7e16e497196cd0c365874c0789d901bd5fce1ec81ceafd704fc04f4997827a027a2ccc599132e16444ca562f87a258ba4d6c0150016037a2ccc5990b4226b256dc5a315b55f7e94781cea9df47bca7755df8452577c49f54d58c361a6c34c94d4ad9b131c39b84ad094e4dcc27d5435845232d62fa862693a71d5449242298c22183c5c4409f8c421ec4bef96cd0e6608a44e9809f0c4232d49db94350b7132d62c78cb5071617d408e97cc996b188465a57d7afae0c8265ac3e7082e4edc2df943d0972390ca788cb517255f7e114858f13a6027c310811d0f62543cbfa97cdaf4627fc313889324c6277c9878a26af8f039cbdb57a38c2227fabc5c3f11a855d3e039938aae0b201c68280a307ca0a441dd8dc2a4c3370c68283bb24c15b36114809f0c424edc28a563181ce58c2ae9d6c115e13aae31085be8453027cae98ef92a1e5c2c75587330e1208a408e96cd300d3aae77c950f013e3aaab66ca132f8e12eab57c5df0bd2145aae9c09f2e0a5abcb5296cd0e1a3be41c5956d2fc2047450995d2ae0b027cb8296cd0e1a250408e97c7300d5c1639996cd813e18843d8838b1d555abe25d96a58e661452b4fc61b0b0957fe65a95feacd701d42385669802a002c06b4fa39f4618a2b28c6a90cc1554633f94f108a64eecaa8548d8c2220144039263112a079c0908628a3df08048f753118b6216b455a4e3f9c7e11c28f7c3bb05de4c42755c51528165eccbe3811daca2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8e37187e503f659443428da28fcb1b8c01a84db0e421b4cbff87e50e6e1fa474147e58fca15246c847e592821c3464646e3806a136c01f842d2ffe39143cf879d03f61b8c35086610d0a1f946fc88ab0f1a37a2455cdf900d612a4a0b94791a891f96035823d1c3e1e3470887158952023a371cdf5047a386a332c29d085a1e7c3ce81fb19aa336c35086610d0a337428cc7810f1a3384bf58cd0853b146465f80350a32331c26d8cd50e2e1bfc36997ff07860ee4371873717f60a7415a825700e24f44bc6980b19c1146601a87170dfe1b4cbff8e45007e01ac3f286650e2a1cdc45584db1a3231e4254829d115a146468686850f1a346a14ec6ff07860ee415c894117f60a7469348ab80d61c5c37f83c3077222ac45682b9128208f46ee48ad82660222455c6d307860ec41488d0309be09cc5e14715806a5ffc72287150d0a1c5c37f86d31c0a1cdc70f84db18f212a43f48e108e2b00d438b86ff0da610b4bff8e450f3e1e740fd86611c0a1cdc26d846518f1146600181fb0a3200fc108826d0bbe10b40fd85d70f3e17a41e293310cca01ac01a84db0e2a22ac42a8b752636347c01b87871d4233ac25494168fcb00d438b86d31c92136c70a8e490dfe5ffc722873718f212a473f87e50d0a3a4c3f4c54919191f9672297ff18f21bfc1dc81fb2ca2393c6f692b505362fea371c2970536250465d463f8006362228dc23d1aed146671497b2806b000c72c97fd1cd200d40018e592ffa39a4216879f0bd20f142ef85d703f61a14998978d2d9102d63cf9808806b39cc3c0878d1cee5fac73240039b1a3614bff8e450f3e1e740fd980f006a19ec34b88ad0cc2004ca5a80b5265e0f0c1d887130e660a4428c84db1c4a000c69d8b612f9e03bc67245199c3260645b08df10476335c077c1331f5d02d63cf80b4806b361401a84db09ba03bc74682891a2103bec078d85006a13746944035affe115472280352ed603bc74693851c2a1c9463c84b900ca5e1c0998dfd1a2103bebff80352ed6603c6c284551c8a4e145b08caf16ea213c4299327105e606c92285350e4237c201ad80f006a03bc1448d110fd232bc67340ef806a1c4cc078d851c8a35547468e151a22000c6998b611bda08ec6788cd4800719ac02d81210a6a146c43b88750006146496593270fca585c077863f057a1b8a6aad80f006a34a622a85e90bbe144c657cb61195e34a46ea825519e232ea694c243047a32fc678c06502665e1a657ccfd047a33e23f4c4550bd2177c6784035b01e36146aa8caf0e261fa4722879d1c323854694866b006a2d844278dd5264e090c120935d197e38042ae841f28664d12657cd551b0a1c4cbff8e45024e32bc6fec0a307860ec41488e8d04e62f126aad80f0e621a04c0798151bfa35541218e509aab37f4712823d19aa391411e82391c66107ca6f8e931d323554beb8e94b037049c6be47e980b6046c3f44d279a6634a411e8d26b02b11542f485df30295dae3cf976ab03311549c2c5e92709605e02d941cb02b2d8428958138d2e456ac08c73322b55c1e9aa915a806b00d4b83580f88aa456a71bc78d0f2638da6fdc55f1bf55f5ebeb8e48b00b1e74353834d0ef15f5e557884f264e5f5c35392451bd95f5e3ce87770ef215741a6935d1bd95cd6b86816ca9bf0124a6f4ea18f025cd47424e999d321e0475057cf9bfa08ec7124e4588e65f5cc0292eb1c8a5f3c240847b1c815f3e6668475198d3916beb8473300a4bac7228cc92f9e38f2c02c47329d25ffe2f485d709fa0a2427d57d7afae01942ef8e450bd2144abebc03f08e6023a722c4731c8a6014c0756e9affa07ec34396511cab37b4728c23b1c29391672297fd2ffe5ba47244e45affe11cc24d94e90f3a391471497d71ca938a63c487811c525e3472847158d8e1c54371580faffe5ba4663580b8f023372c03ccbb047a32fabffd7ff0916124c2398ccd300b00fc035808eb007208410f57ff9b2a5ff60fd867b2e6559463cf879d085a5942b08c79d2c215fce3ce97f18d4e1ddabf5c79d2fad5f9623c8aaeafbf1c9c66657d78d4a15d43bb578d8f3a0c64bc657cf891a3962bdac5790eed5cce3cf879d085a5ccabd9c79f0bd20f142ef85d71caa38f4baec42d26611e3e3c78e72ae6b1e743af570789c24ca2b74c47329d15b9614d8be2ad3b1e74b4e56c99cee1e24717566b8c6a1ec2b2bc79f0f3a07ec21586870cc13dee1388f7a84cb148c36c8264947f1b6c3708a3eac470f8c0ea561788ea136c335845d00024ca2b04c43f049e090c82e560591125c7aafcc15b25464462afbc605274d0e761f782cd081a0e7415255df87e2184498555dd87b61b6c13255cf86de5c7a61bc15b24ea4b1c61b559f8c320ff4276558782ea4c3c1b396faab030e5c1ad500386325c1a75dd0031e9206a475d500383560694801535d8d2a4d7268cc4e1006a34644395551ac2e495a61bc5911ac92f465e88c3697933c1423b8f0697272f243708c8c946f2e4c51b851d147d2e4e295852518f110661ef8b9308315406128824b223528ce294852f146553be034822aa9ab0f84b64545b8b6218aaa1ac3fd2c114d860ba83f52f5949de30381dca3df180c31192c524d947a6460966489af168c3aa85ff0a7e183cacf8893112a21f493385510f4a1e841cf84d70fe544d61e882d90db6) (ReplayFast.packedGroup 6 0x18c430386f3124212dc49486d92182437426e85271ede237c099943c80072fbc4e7829d195a1c0c329864b004a006c009865d08564c5c64685b5077e0ec4001875f0eee1ebc6d18da713a607640b6832307164f7497889791aee0cd46af47038e06247430386590ca610b4217842b0862185c2f680031ae6456c2898711056235dc1188d7c995b36ac4e7864b085e1974218875f220a274c3038cae853b2fbc325865d053a32b430389d3264532b69d3829d99c22fbc4e7829d191a10b421584b50e6632b2675c6052bdd3386381899c995b185c656429d885a10bc21585df000636ac6b985110e660a72657c6170bd9273e0df864b0cba274c3af8da08e0710b42158caf0e0633ac4e78d8708ea3382381c42d1b1211e43818d9499d733ac21784310a3218bc31885ec8a3310b4381851899d732bc21690d719d611dc67090ee995f32bc216842b1b0a432485c8d8308fa323485e4d0d88f2436a381c4730ca61c0a678c42d085633c485c847f217d33c623a848b219d33ae216842b219211d486b4ce788e6194c32586ba8fbf1f7c93a4ce5859a4bda271c60309c63312670cd8b1b1a32348724cdd87be3326175838b1b8532be21590ba991b18c43179286990710b4217861f0202144a63cc3df08392fee03c84b8915722ac3134bef93725bbc4894bc389be4302455c60f137921762d189b890a30f743f4c80724ce59dc68247dfa55633123c7c0a30a9f58f466244438a9e110a1a2c34528711b8e03494168d0b0f8ca98466587b61b6c2fa87a68a33146487390d908fe433229ac535202e158c86a45358ac2157c81145198a32436c24190ca8a33125423e90ce878b0f1484c824d211d0f16124824521590a766ca82491af909a623a88512de5095e364973f0de5090635986b5190502d602680351a0253e201ac0b5006a399400196572e32095c71783191ce61e343c1824084af1e2c3c982419cee1a6473440b5848200d405a8e688483000c25694e8816b02d401a8e2f2c221e3a05ac0350006595cb8c8319016a1a9c9a080032cae02d434e8240816b00d40019657016a199473440b5816a00d40018e772e320c643c08e72848300d473440b58006595c34c80351c1a379411e8e6880ab0f749488cc4806b0154001868708561e7c3ce858b2e0e000c34380550b16456c001868700aa4cdc01a80b51c2208f46f440b580061a1c01a80b5053a0f14a7a94df1c6d02d62ef80030d0e01542c593370bca595c34f858329e200d405a8de708561e740fd8269083e09047238256853b000c34380350f3a15343af829c848338041208dd4878b352411e8d44853b387c11e8df884d31e3474d8e1f0dde095e3938c9b047a37ec6f0403580aa000c01a84b11b290156001805504ae09a4b7480032cae397434e8e0904763782134c25700aa09a412a8e0884d3000cb8c825703f61a1cb2886ad04d1095e001971904ae0c6402a8cc919ba5ff428c8cd484af0154001868703f6095c66497fd1155095e02a800304ae5ba470482511c55095e356825680ab11543cf800308561e7434397070006595c02a829d197e5f7c38f8cd50d2e336a14ec0550a6a1c9c38f83c500060a74b2b45358d0a015438980b51c8a3864bb584d11baa1c4c712949f087b18843d64055816a000cb2b8e450dc61fa434280551c3238546ea82890d2e33f470d87df2d564914a70885d1a9220bc0d385351c2213445e140558006595c37187e900aa0a7634b829c80ab1a1402a80b50006595c3448e45047637b46f88df50512094467c845d1bb21f7c42e94e1105e351421e81a709a237a45e1c4ad25d51fa622a981319a91b8ec0386ad000609a4b8c4685816a04a40928e19051233f205ac0032cae1a1c2f485df03f602d434286e319aa32fc45585110d461fa2455ccbf19aa59443f446e38006379c36983c307620a443718003009a17a42ef851300ca22b2371c0031bce1294be980cd25d51a1600196570ccb5ff4c09463f8bbe175cb3543c59c3608ec6fa40b5816a01e40019657078a5ba4c0984bb00690f1601a86ad016a01e4001965708ca12ea05ac0032cae02d43518035095a5c6413480032cae02d43518035095a3952134c07907860f141dc825704aa09a205ac003006a12848ad4035a9d2000e0fd863f0cca594433180b52ffa000c01a8e450d0a392470a802f09b64ca4094872529411a160fd863f0cca5944342940b2ffa000c03c82551c3e095c1a693428ccb000c31f97fd1caa090c12a8dd4853b08ec6f640b5816a18fcbfe800303f6385470c82430d0259446ea40b58c7e5ff421680032ffe1e740fd825504763a346f6976b016a1aa4ac14003806a5ffc00181fb053a19ecbfe8e3d0cca1b8c72f84db22b61e7c3ce86970cc226943998e628dc7000cbfe97ff2ed61cd4731466580060a74bfe8e09006a5ffc38987252ed6397a14ec0031b1207ec14e86650dc6335c3409651300d1fa611e8cba8dc71b8c21697ff0f3a07ecb0887e90f1a1e1c74d8e9f2ed602d435295828fd310b43cf85e9078a177c2eb81fb1d023a14340878126623a1a371c03f0fc9199614e842d006a5ffc722879f07861e741dc81fb1d1a392466a82890d023444b2886611c2a13746f686a11d220ad414d8bef095211a473f8bf7150a165c5fa429d853a19946ca8d85007e1b8c3f2c06b0e29)) (q (ReplayFast.packedGroup 6 0x18ac04f88952a8225ba42ec021043e10b44d880c926e64b021dec6530cba1de42dc83bc9043201c44a945a87b30f6488c46598716536a325c64b0cba1d7c4ca885d0eaa43aa2dbc7552d99146628c911b2246094477645198a323c84123916a8a3354041228f0e885732b483a43bd904243b2119d46d046609141248231229d08ce4d08233228d044e0558f76804b040c15b402192ae009410f842d08563e640128659043e10b49b9842b004a563c3698515085e50a428c96a70b6e000c4e0801b0026008406b811307c60fec4e28ceb0b1e17d41ed83bd11551966ace89b08b6f009400189c10cb214bc2db8da311e516de01287130b6e1464476821f085a10ac4928e69096d249621780031382087c216858f0a225a9ca1485150c1a038c4928c828cb30b5484a45b78856196427f4519804a087c2168991004a397c3698003133a014c28c802519e213e4943861b0b6d39a609985149cbf087c216842b1f31393e2d88626804b000c0128e45885e087c21685110c3639144ce4d358cd63462012c42d043e10bc288860d004a163c00189c10bea34d2641c6271126498c64189129a6b39a43134025885610b425b84b52a06087c9b98515004a26c41f19454804b087c217842d0a2a5a9c00189c1004a006c0098021020634d44848f4e99e3087c216915a99d74f5439a841c99cf00d46e08dbb0a92373a346c3c30d19320e49f8e311379087e10f800313812fbe2fd853f02ba399a5d4c40109d9299e123823104923bea4e9c03505152696884911504763ba24d0d143046e45a215dc53f02b60aec3f9409f8036004c044809e92cb03fc6b0490ba6be5e2a10fc21f085a10ac4d089d30e6612e4485801b00260222485c21f13a61ccc4d0890b135217cc3868c83134a25941fb893e93a7087c48589a90be6439429288f30e1a320c4b2893f07ee184442e8a670c4e225493389d3019226c2533cc83127e04ec0718dee934b320c49f842d085e10ac25a858f122637bcbd680e302ee144c30d89bc9343087c4ce890b13521474872873319e125e61ef8a6692a744f411e9112929f0f84a9d973a925f261c497877d127d2526670873e9217242c10f842f085626c472786092fde13f43989197245609241449066921710bc215890b2fde26c214ec0ff0539242e4858bef043e1cbc216842b125e368c47985f50a56267425a870d0b1e253ca66490b843e1b4c3778bef125e1cc43be89490bea242c3d34949885610bc10f86d30dde2fbc497860909fa028c398877d11a6209c4ab8987256e59144b2490b87a20f6c4a448e7814604ea431c4dd09b63dba32cc6590c961bd2395c6590c961bcc32e875f21fe44143aa89a08e530b24395410da176043486e421f938a087c32c864b0e5233ac37a8e5f13611ca6431821f12a6163c37f842f0856270429789b12fde397c369895705b61ca43154863843e194c32c871112a6163c216842f085623cc081943d0a2613f430d86170146032c06689c1137a255c4978d6507b217dcbec8894843f000c10f482192f21dbc4de468d806a0a3210fc6530cb21c444a9821f0f5a270434688e721c91a365d4842d085e040c289860d138217d42c7864b0c4e1a347348dc71251087e4e086530cb21c445d489530b1e087c47387ad0d1a0fec96989b08d1b27044e289871362242c49f4459b006218a10fc9a50cb2194c3888953085a1eb4908922b0d1a087c6739234843f10b490882970ca610bc32e87770ef2157430d8579065a1164289905310c60ac402f8821043e4562673c64b0cba1e043af9232934b27044d28ce70f5a10b421591fd242211e491549a58a5214744d249b197de24ba4d0c9b10db22682734c89524ce274a731c03507860ec41464e5f885e10ac30480d509f92ea6216842f0c3e044428948ed8cb2192c2158ba90dea13fa473c8e711da14944d24e5d87c6105a72cc1a51f8d239e29188e69cab0f4472d4e51af164994b054d0d82ee4092678ccf1085a10ac85d8d0d219537ee2fb83cf2bbd25762fa83d12bbd242e2fa86110f96196432586f30bea0f449cf87a71cb60b34485895d146f0fa46fd49258bee17c44924a33946e148c5194e4f885e10ac39797ee9c9344640ad956690231674408978a9bb311cc6ec48899112102a722c5b70a3138f62dc90ee9c6f550444a4e33af522352717d141235a08c48b0481190221892715d361122524262d8859b121138a601a94a69bfb032409d4dfb81924a6a6fcc75925093786b9088830aa937662df85188a0710bc21586ef0a05368e217842b0c12032c27e4da182da07526c8d2732c15362630480cb03b9299e1c58a669b0f0f7c1924d558c12571a273ce5b0db2234c43484e69a8b11ec76e4d3b8eaa34a2699d11d221e08ec7774d2987a255ca693c3d7251a55224b4c75512d10c96175838b0649347e1e8966c9a370bac1c583f906ad34466ed8ce1a58e18aa473c52f11cd25a63ab8968995b3b9411a908c8a07182406a8502991b2254933954892a7254c329864b0d79274e4d4959112ad254e28c93d51339253e49f80e712c9242e48589a50dc2254a485c6d90db6253a2d6c5ad0b66242a4e7c3fd29f524a61fd933e924309bc7c9491da2f211ec8c148df8c220fd47d14703ac0a18aa14ec40324d1000e5f786590c9610b421589cf053a32b438180030c0a) (q (ReplayFast.packedGroup 6 0x10326a1c3fd2ee1340eae68d031a8535e6231969e9ae7098405e81092b6135460db95990815215693192548d1b0f2cbac42ff806a35f43468d7305fe21526a6c61924a6000c2764d4987e23506b7d81e49a330e1c1e88e509a2b0f3c1c38d13a51e4462684c5fd02be37825a9c17716a5340e43f881499ff0d2c974428785060a1c1e34cfd88fe14c49a3941c99f3025c021800299eb49a4678c3a903b533ae1308d5125691a8636486a109f5339e1e882df2e5d336e2f8862699a320144658cc689fb111c06884fc998f341466280a30da6385a661c3d12a7249cc68f487b8c0a18da001c00310f532ee001943493b3000c4ec464f8006193a65bc003279132ce0019642995b000caaa4c8380065862615c00327ad2fd600196ba97e3000c6bc4bb7800653725d2c0031c8d1ea600187a895d3000ca0d49c580064e324e0c0032bf90c4e00183128c7b000c31e49bd8006344a4d8c0032b051c1e00187069323000cafa46e580061b923afc0032af905fe001817e852b000c14a466180064d9231fc00326a913ee0018660804f000c01344e188fe513cc0b43c38f5a39aa19ac03b2991092e12580351afa09246b943238bf6399a17ec2fd173e1b645d242fd8dc21b6c615424b866a0bf419180351c0236cc1258cbe864700d41918cc3048a32da191c035048e09446db42fd9b2a0cd401a83b1077e0bf43af832285fb0bf46ca42ff8f3e19d437942fda8ca36ac19a82fd07720ec420b87af0e6a175c2f484fb0e66177c17f851086030e1ca9142ff806a0f0c1d88dab0f5e1cd414687330bd21a6c0358997276213845d342fd87720ec420b803507861e742ef85e505f25c5c17e82ff06024f1437187af13221cd4b4e828d060618fc03580650b1a26f4078463fa82e0bf2181c03d27010c061dc83b1082e18fa17fc0351c0236cc17f8e1e85fb00d417e8db71b9e0c046a042fd85fa0bfc1818d4c935319d437a44e1806a13846d98cfd04ee38624d0cb23184a5d1c63f4995adde31fa453c9a91c111bd639a86f490e71e74be84335866a35f242ac2491b291eee12482311bd9138601a84e113423722270c27104de345219ac3351b2a0924270468f84aa00d41248cb689c300d46b943bd8076023a19ac0031b5600d43cf83c30bd21e741d885d7066a07f434e98050cc21b0c4c693af0cc619e4399828d09f60ef468b88550d1e36146cd80351ae609c45db824709b6138466693b11a111a3e03785d70bd213ec3478e411c9a1eec9d8899509be340a3ddc0351b76091c663468f8006175c2f484fb0f3a1e7c0fe86610cc660144d88e6d1ce639dc3a08e6f006a419c0fa84230d8e1a3c3dd88a710e6342412393b1199926c624689b1282a335a4d8c06f09b632cc4cac0350762175ca0b93b103ba265413889a184e633d24cac035077e0ec41948ae9177a4cf45cf4855806a38346d98e1b1c32381470f8e2103ea00e436384db08461a3c3a0864310aa5bcc221848d1a921b8c65f43bd9b561b0c39996ae866b36ac3cf83c30772265419a869b0a1a1ccc1598710866b1a6c2f485d7066a4f6c4c693af09f60ef47088e0d1c32381470f84db0912152463b43bd87860ee415a869b0d82198c01a83b1051a175c2f493db09f60ef40358997276226844d89067046237924d8c035136237341188df4936300d44d8829b0462339c6e48dbb09b62fd24d8cdf11bba33e42448d18934300d46e082311bd10ef61e183b9056a26c41de89a1138239942468cd0938312442448ccc9343268401a8daf19ce0a6c5f843bd806a0ef46e6433587860ee4bf582b51afa0efc1dc93ad06c235dc4e083351b4d27069d68d5e866b367c19a96e4937b175c2f484fb046237946f88ddd04e226e626d8bc49363377411d8cc6932b26546d549a99baa383470c82691c09268611882471975267601a8dd51b6608d465f4995b0221b0a4c8c79d07720efc1ac83570d325ed23afc79d0cee1d7a4c3c6450eed25ce0a59289075207624b7c3f1079e17dc0e78807291a591a0e5c15b039525a62808cff1031255e171852f261524fe00183ff04c20bac157962d038a1b44b6b802714da5caa0e8c3dd01660742497c04d1bce52fca5240c7800602ec06349258006030c94f4913a0263b4c0cc8fcc8fbb000c3ee80a69167003c45949099212244c7c884db1f1d244e26f84e123e9242690f8f9309ba4802325cbcb0b4a29fa217d7e1085e3b7411d9082885f095411e8ece885b0b44207421f870a004e16e840e80072424009864b127e000c4e0821f085a26e42f8842f137a1644bd880e30a2910be10f842f2d4d24260018e4491e70f3cae7486f90fe21ba009c013130d23b6297862a91bf525c44a48ab81fe100c96e485d87960de42054765879a582a395c3d1273d197630e829c8cb31ebc9d346538bae177c31b43bd9c36091c66d402181c60ef2009c9b10026000c010925b0f5a1caa098c2e100fa04c2325c21f085a10bc30f85108b5b0fe432c450387164be2218c3fb25690ef684396b0813f0324145401b82ea237a009c85d11e6006c009809f01120ef403e8912877b543c3b289691dc1027e001885d0ca619743bc83bd013e23ca1dec9c10862163c2d689092752192a04fc003043e10bc04f8dd9077a5a9c4b9409f8006270442e80211362140c2fa81c7080a38ac4d4892f0a4a) (ReplayFast.packedGroup 6 0x4c6c709843b10b6001401b907311463f5c427d4f522051c063638701109d1e4e3c990b499e307b40f585d119e13a1e18c94c29d07003c00581949cef0f6c16c97c90f4d39be0e1875f0da139b644a8d9a9cd31cfc9638d9a9cbf0a3c722d71909fd18fe731879f07fe4b7413082b30f3a18fc37886ed05ff0ec417f4e2f879e4c22715d6ff112938961e788411086498c4039255033a073270fcfed03323c724ecc3ff13b10a1e01a828689fb182427e490f87ea243a0e5c5fd0395074630081d09c3b0704b3e4443806e110a70dc035295937de01e94689b8b0f84b89450387f2140a6d7c4b30dc51dfe23f98168cef19dc3bf4dad806a52da6d5c67b2e4935de0fe96509adf00d46e2421b83ee086a687c1ef2ba12fc61ff979293b35b645f84977a69647b2334c9030cd125ae1f389d892570dd4a9548ef87ba56f245bc035116d1ea633a8d0e862300d4188420184021ea2444c2f30e99196e30d97088537098474e416f9112189a011c0cd2cb100864aa816f00460f84b2781ff03f60a2c47780c901aa196c32686f312c607f414d83fd2ed224ac39880211bed24ae84682991f5923be1f0964f0da607fc0fd828b014623ba3ccc7ab2209008e4aa81ff03f61e64b27925d07d2008a3ccc16f12aa1e644c148ef8a9e24aa3ccc6d303fe07ec3cc809f11de24aa471c0ad0a9d1e6616282dd11c50a6e3698053253a07f46bb8dab05361cc46b7416f8f32260c0b7895491df331446a87d11a0a028c477828a927758bc42147998f322552477c3e500451e6616e88ef03fe07ec04f8799079e24aa3ccc799127607ec0ff809f03f625ac495960b2c66210a04fc3e9013d25ae0fe81fb06d608e4122837712ee36bc6d682af12d53826164926e9bef3ea414d8f9a9baf180418f4dd5846209248af4dcf83fa07ec4d28231048e3bd26d9ce6f003d367e1e783f10c2237ec206811b2c1936761e795509b2307e404c4d718b6a1c2a4dac5b5262d259e1c28dd68ecf0f3c30081cc8a37593c4c6851a82df0f840fe843107f6593c73794ab0a35008e4b58023002205bc49589670c9a197c3b3976d136935be0ff82011b3a367c1e34d39998e210a689c101117532d62fd87550b2a47a24d4c3d106f6364495d499da58a3aaa4c4c5b50c7109de7228f6f04ee397c7ae49599cd20e84aae494785ce55724a2c6111b81250eb7a840a9263167c3b78796921f05ec70448f7879e344a462c6110b6232d2453c59f1a911eee2d595f88f3307f40ff84031d051d862d28cda8deb3dfc7c285631eb10ad620588c50f31007e15a801f07f60fe41fe80190046255449d8963057a063c0fe890f043205d481842b5803e0fe44bb401f8c9a197c00f83b1056a1d844aa841d12ce196c0fd8dcf1c3e09c474d89a904923a4a15ac01f0762105c3dd838b003e243c4bb89550caa193435e81fd03fe006401186f505a60af4477896305660ad407f8733031e24ec0ba8d6e8deb195432686c10cb607f40fd8db3133a38949fc84ab0dea229a3ddc01f0a3707f40fd851b1c2a36cc11b8dd48a3707f40fd851b0f76371200fc64d0cbe007c1ef876112ce39da00fc01f128a07fc10083c703f635c41388d7a803f07fc00c80230402007ca8783df11ee251c1e381c11262063c4c4401f92b239b432681fd002207fc00c865f0402386c1e380a7003e1d8409982b3128638ac70e8df7053234e270dc64d0cbe10543b08e2b03fa07ec717495992aa105c1ef81fd03fe197c0fd823301265c5c7438733056a3a444ac82bd1c353a4610281fb06fe1d5c8924e8783f607f41198e858caa193435e4e6d928a39b474283df1d0e19340fe865f03f61d846994e8783fa07ec7158ef304e23bc411d91129d0b1074736c1ff040239b41e381fb03fa2742736c41507be07f432f81fb04665c5c0fd81fd12ce34ce6998e6d229608d47894e8381fe0aca4a2c053128a4a72740d12322d609bc7c5494587be251273fcf03046a450a4a2c6550c9a07f40ff81fb264a1af473f89451d0241b482f872f057a0ad44ac4e81928a07ec0fe9325002207fc0118e81046209bc15e90851ebe2564397863c9d0307ec0fe93250cb6426c4d490a29cff193432f87610eae39de0fe81fb2112427c11890709ce71eacafb401f8022006400f81bf01ae029a737c1ff04020f84b27802b078d39b612382311dfd10feb04843f210608d48354e6b83fa08049dc4cc7900e499c6634e69aa9249cc42e4d498c2605dc6a44e6780fe3aca732c3d52e89397e1388f6092cf1d5c4b34e2b8eae251270dce1b1c55391e0d18eda9c8b09dc836826f213509de13b827320bd259e3aa89669c8307f483b81fb20be004400c823501123b42715c1fd03f6418483c8231211d386e0fe81fb2f9641da19cc2e70671386605780ad15e128fe51f8a070db228324dec2b9137a0aca4e0c2b92db2270206cc01500160362708c61b08c64e6a706d2a324e938262ca96d0998333040f24e058bf61f52700d0b521561e1c8564df587e20b2cb0a96309be3100c9294ded82ee1674bd64de9820251726f2c40301fe07aa6f0c6e1107d3776295945a9bb314942f995de9b9b100c6a64dc98cee4b3a6e0c5a319b536ee2df90ee9b6f16743134d9587c6181ca828d9503b1368e3078cda9b3716746b24d95ab3e33e46ff4d858c2258c241fc3d1107e)))) (q (q (ReplayFast.packedGroup 6 0x4473748fd802233e2350c0110d4123ee0088dcc91f300446a648ad80223652445c011127d218e0088924818f004406340038022000a42fc01119751f6600897328ebf00444b5464f8022193a383c01127051b960088c828cbf0044bae4655802230aa326c01117e9146e0088bb689f700445d2435580222ba214ac011138908ce00889b083ff004438341fd802226420fdc0110dc9074e008875e804f004414a4021802213ea00fc0270023004472088fb1116004432a898d03f6193436084731d0a1ccc08a905f115a425484d909d09623a6484840198e2e1c848d140118022146c4314011803e07f40fd82331116195432686bd00321cd43998e6b2db233ac1fd835512aa217c008401f83fa07ec119888b0caa193432f86bd0e660064b6c83ff0ef100660fe81fb0466222c32a864d0d7a1cd40ff801900220e141bf838911f2258c47e401980421f64136801e8023004400c81d3011204540fe81fb0466195432686c1096211cc44586bd0e661cd488a916b22ca45b474c916292c7497400f48fb83fa07ec992451b9116195400f83e10a36222c2098db2915b07f40fd96b491471744276488b9116007c13680212145222e85188638042217e168898286ab0d544b8837111f9213e0ce81a71d7d1f663ec80208fc71884b3347d993060afc4b147d78ede00123c6c3e719f51c064318f648d8f02ccb138dda8d17032c304861f020233d2333c0cb2c0514d608688631785128e1bf939c86ab0dac1c188fa86a3498c66842ad8c2237d2142c52f2bb909ae1c28d3a845b0dec69442138bea20fa0e9c1fd03f626946e78e7e8107428c772823b211900ce1048cb2805b0d541a883c6800b00b4863803321ee001424590e2800b020c0028ee2810700cc70990f6800b00cc87b884f000a43f4041908b00d2074c880803321ee36946d382890d0200fca3390a11eea084c7148cb90506094c35490b521aa22dc1a2885f25d20ab47d541d3a14200cc87b8da51b4e095411e824904a63b8c8459073216a00fc65c822c800b00cc87b802d218e428412a823d0492094c771908b20e642d40028f75111634d43808faa800b107c88181d3006643dc6d28da7050a08b4880800521aa12a43c64005a1c600cc87b802d000a431a0e9d0a103a63b8c01986c683a742840e98083211601a404741d3806643dc01f87d682ff0bc4add4083806643dc11e90a080a34f043bf40338066422c345808300a23b8c01690c70cf600fca5e90d502fe43b4259826b1fae074c20f808f0d82440c0328697155e3eac890910083a700cc0e9908a84d700cc84594e103a742d411c90a082ff074c7eb94e102fd074e87180511dc652f486a80830066422c01690c7248a216c9658e95226105fe85a94f51d21020e01690c7010643b424490e2810700cc845868b005a431c33d94d30cce4352028c8a3006705fc77190e300a200cc7494051a1c63b8c09490a0806705fc77193c72046014401690c7091a09ac0e98fd7006e020c3ec92cb155e440c0198f7520063a6a019c02d218e00cc69f907284d705fc77181d31fae06940cc90b5278e408a0bfc02d218e074c7eb80371b4a36b4839817f04d642847d58f7521c600b486384dd04de2bb409d87e310a600cc195848921d909ae0bf8f751b4a36b483980691be62d84850910121c609bc01690c7024e1c7c00390d5095650520bfc069007622b47d5803b00d237cc34e968307fe074c87184a304d64354255947f02fd09ae8118057005a431c6d28dad20e619cc34e9683065a01a40e98fd708aa11d413590ed0966023a135c53504d5128e6d28dad20e64f1c25141d38d3a07f46d28da71c36157474e8ee31b5e01a4b41803d24d643b46f983ff0a6a051c6fb8e0f06a2009c14a926904ce17741e380a103a6038274ac4db09ba43f41448f749c373a54a7090731d3e37cc0348e1b1dc53a7e871802d218e3a54a70907300724f1c811869d1d3a3b8c6d786e321da11cc25590d500be116c42d92cb2de64cd487e9103131a0c6c1cb868502d53a7674a94e11d37386c8394e9989b65bcc38b94a09d2b3a547498ee29d2b36946d69073094742d412290a0805b3a5477184a321ee00b49fd908a805b428401684a321ee08c483994e1047242d2251c4a3109f41cc12490a0894700b442784a31d2a3b8c257878c9d2b00b470990f71c3641cca708e93a16a09448504e918f22440a70dc24721411a2e34590729c270954850478d8f1a43b2251c02d094642d43c99073049e08dc77186e321151e4e34394de89470934a749072805b428470990730d0e1e4c99b802d21ee1e4c8768e1320e6128c20f8e1a8947128c87b4e1b8f1a440a3c9c7931dc5384e016824921ed1f5e12490728f2700b4363c25521ed128e3c990ec805b428401690d529663b8c251824720e500b687186c71f56016c85086791fae048470986970d8211546d28473096212b477190ed005a08ec0d3908b01061f5c993845b0a6a01cc9e38e1b216a09148394e13a0ca1b1e363806500de3b8c451d08b04764282363c6c72141128e25194e88d8f1b1c83988a31dc6369470d823b2115228e25894e88d8f1a2c84586c72142228c1238ee300820232451d0a10962091c771470196c24402363c1031a2d1a2e11890a08ccf11d4871400589b61b1c38d868b0916199c21187012c2e) (q (ReplayFast.packedGroup 6 0x10a62fa899d257501fe03f89b6884f0ff4451948680ff01fc4df860f19b6241444a433b84320cea211c9bf00ff13ac273807f09c6169c4db892d0c0e5424a4380a302a612742118429084e21ba275cdcf136d139e27584e7133626dc2c984e5927226da24fd49d2e7501fe27184e50b4e26dc03f84e71376266c49689c30b2654d424f88e489cb169c4db81c70c0e521c0a984eb1b2a06ec309855889c7169c4db807f09ce138c4dd899b1386164c296851f12321d5447889a710fe5674468926d1259138e273899b274e18144d3860509d632ec30384e50c72163c29085a7136e23c469084e3127913ae03f89ba89cb06e448f85211229138e30985ce893f499c432449dabee269a212c75503a101fe4db807f1a9a138a03fc92d0b4e01fc212959d134d01fe03f88f0884b109403f85a70c2a139c24e88dd1a12181c475449d884a169c271858f0c2a139c49686072a12521cab186370146054c3d5849d1326147c4d7449d884610a421385f90aa6220443f886911a213ac36c959112a1109603f84e30b1e139c2118425084e12744748923123623742fc89191102219c434849f09ca01e49e7486f8bf21394437855291d3169c27384d107c6390421190ba91cb108c2128cd0893b169c271858f0c2a139c211842511d2220443388f50c0e23944c5849d0d6234944d148e58b4e181c03f84e30b1e18542738423084a5674472849d0d6223ae69288ea91eb23a444088670b4e138c2c7861509ce108c212891f1236127443d86b10f56249a474c4e30b1e23a448c892291d301fc2d388f5133e567447448f58b4e181ca43815309c6163c21184290bf6154a03fc4e30b1e244449a88ff11ea267c480807f10ca241643e891891eb23fc49a85a709c6163c211842711ea241403f8865107a24dc4919509014617fc27249378846109c056860109c923d6271858f0bf223d4440891891eb23fc49a85a709c6163c211842710ce21a403f84e5014602b4a8488f491ff24d448885a709c6163c2738423084e262c47f89930bf224dc48c891b110237eca8449359222045427389351296262c68489989297148429689a2926b139c2718911126a169c2c7894b11fe24dcaa3891a9297139c2718911126a169c2c78521120224dcaa3891e926b37344cf4911936e138c2c789391221246621184291905244649685a70c0a521c0a9925b09c6163c21184290bf6154c440887f10ce234448c893500fe244249ac4e72dc6252a48cc5a70c2a139c31b87ab2dc62544296894a8b4f32ec4c244e389c6185431a8cbb09ce25f430385a71231138e30a8d3f126a36944bf84e3125924d66d284e7126a25fa6d2c6390f5639ac9bc87ab09ce262c3588da509ce39bc4c54da5884610946d24dfb90d2028c27249c38f56270a4bfc4e70c721eac4d789271bf624e22d3c97f0b4e24e248ac1b90376237448c8d21122939be2d3899e8adf15bc9bc4e6ba6f2268a720c7bf29e649da70dc3e924b202f40ec80cf11f5384e21184292a921d7499d4dfb8b4e266265dc9b71976373e27385a7133501fe211842500fe127a6e6c521132536ce3bd80049b5f1134225800b1e01369ea6285529b4b42f487393d32199022e020806b0115342628f852711c93346358849c926b147c4cd44e38846109c27149338eb23422443c77b0fad139e443858f09ce238665d89b6910f23844439449125923864db96ef1221236e2e98d7889cf139c49988e111d224e42d588da9267221c6908984910f221c49e48e1910e26142738423084e334447089150c0e558c960959d1266028c49a85ff2b221b84469886909d533464c284e7115a0ff469188dc926f180c211842919a1220e441911889cf261408a8da5126e18644db8d4d0c7255fc3d584e69a9b163c49c4cd18eaa33446de49398c06108c21495350eaa4cea49bc603110e108c21489372a6a1d54468887f0aa2163c9bc8639126a1eac6a689389b4b221c6cac93d115a24b26a6c423084e149c2714d43a7fa5a9a443c911110e24b4b7789b69a7f181c31a4d35870e5efa67cc2e30bfe1b6441f4ceb8da64afa2acc4230852109c2fd87550ab1139e4d383dd0846270c4788527015a139a3f9c7f32b09221e44395a899c31b646624cd1aa662022271c6d909c532ee21184290eaa17ec99d8d0a9957173c4db4887910e24422e7c5fb0b9d221e2da88871376184c4db81bb0852109c7024c838eaa17ec2a848878b6a221c30989ba910f221c2c78c831375173e2118429084e1d54a9985ce990710a421281770ad130ae1ef93588aaf155c2e1855a97eb0a041884bc385be103a5dbc26107560bc4146929b008a007a5d2c37b12b12c766508b3d2e8e30e257fc2cd1bf50ce671696930671115622a88c695271694aa4832311aa171c435876086d30dbc1ba836915252bb6038889c8e03218ca4a80a08a6b14d43804ae980c211dc9e193c119552abe021975102d12ab630c8a958caa13b252bc6111705271631586290c2229a24b9c61f098e182414a897307720ec4276800303b125ce0df89730bd926c61f18d42934b36f42d28ce093231bbc95f49838476091c88849719d064eca4b5c5630abe410a4b1c3e903b5255630b942688b3018422c9244927f410c824855f20892496492893f14ae057c556493f82b2057458e492595fe2a540ad8c228023) (ReplayFast.packedGroup 6 0x2a841b28a9a9d33570460f4e95aa922b0a749d1db209606847924e9186da0de460b4e8582ba2a4a2d0c5a10c5539fe33094609cef033c0fe4e6f8baa0282735d4190b19384e2d18c8e9a8f0b746a34d09817a3422381c7030c22384c2fa8e1b0c4e38e644a889f24ce212c71b83872fd138de6858ac29c37168c2d88ac29c27496c63285251bf718846fac7b121c925b61f485d30a86258c0ec80cf02d91c0e92d870316e629c45be85b10a4a18ac44a92671a162e0a381c96d1bea57b492d862107221c0c1c3970e8e072aec5618aa1153614942d1836507961c0a6fad25b18ca1494af68df51556310c1ba82f9072242a26fac96d183d21a6130828a904b0ed40f7866089d3168c29185f30eaa1b6499588d111a6235443f886910d6188c2e485c709d2209471c4dcf85160a3c33a9512928f0d9c4a3496d89ce5ae43268295031207f4330896c9b9b0fe4b9d4dc587f639726e0c017001605b26d2c03d2e692b1675395171589367e13093f325413656aa1958e9a9b0e1c69cd4512da534b600b84709a4b3a9c71e4d09819e007a678c52f21c9336e96b8b8899a31ed48724cbb9042579a3a3c747029e151a655cd8b055d326675385b9233d0c1e3ac815d060d320e324944a97ff149c0974bf7a4ce25fcbd34879a4f64e5443c4bdd8d66556a5a8c86f25851f0e3e1864295ef17d431492c52b212af6403926093871acc1bf879a93835d8cbb349bf87b621924ddc5d128a926de44a92672b222f3a3e9c6110fa636124c2c70d0e72261439d421b84362b224d7c4452b1d269e1f68c5493471e7497d421b8fd6086c4cf83872f7e32724cfc3f11711086e96b821a933b0e1cbe4498b8c0e386a10dc7eb06e226744cf8c0b0c2e086c3028bcf04be292c8eb88411052131c16583ef131613bc37f82a501ce269a4c5c2cb07de0f44a1b86d3135e20fa10dca4b07de268c10d84c70c3251244c584fd0b9e4e6c254811c933f26743f58371133e302c52597c323ae268c42194851659267e1b8899d0fd6292c4cf8c0905c6496c57b8cc71086358a4d7c5c10bf637d45bf499f94961fac4ce8371133e268e69c91d6933f267492d87eb07de086e1c397bf165901fe03f821a801301fc00447c780fe1f1a321c07f0c851f0e03f87c28f7b01fc3de499d86e21fac4ce8a4b19220e8c5e7499d933a292c4cf8bf707de0e1cbdf8c88933f2394605499d933a267c4d183872f7e2ffa4d1c99d133e32444d18a4a934f0e1cbdf8b7e934717fc165897f2df126766488c0b0bfe267452582cb2df2268c3aa8b2c9347475c42288010596101430383e9289249640ec89190b1e033c0a98387036205cc32681632515267e1f883ef16a126761f783ed15ee2f744a5c3e912311fae56487eb1295266e3868d5b12aa129c39d499987f60f8413093e72541264e70b957525bd261636980530cea0f846e2826126ee10c4373869d28d600843ce83448a6b03743d58f76821b14d408647eb86e231bcaa383710fd6292c653925b2a5a054c30381bf1309262e2dd9378930b2f3c1ed82db0c2e131c9bc858f193a17ec3aa953911a221fc2aa853d1afa17b24bfc75519391fae5258ca71922149c36c8c9d0eaa1faa41ec4330aad1fae86e8a1d21c104be073812f0fd61fb4931883d2a6e58c24bec3e7123125ce97a92de92df180c716495986f2256464e495d87de302a082c26107d2100c0e088c3179a59ec0ff82b91382042c082895d2c5925b626796c292bb175c3af4957acfe00121b8c371158a292c64c85b90b561d5404c89398dfa43aa1b8c93925ae0dc249cca4b18160b1c49c494b96725bbc64e4935903a146a1b8cca50bea292c1148b8912960fc41e88957194e2b245258371126a2e244a5822912da1c344ae852519221ec4b5b495d85ba25724b6c5f507a20fc45e782d7261225462d28c9c92970dc46374935949608a449a8b88855b0f44156493598de0f4449a411992de367c08c81272f7524f62d28bfe926b302c6fa8c6e86e33294525893517120dc456449399d4e24e249dd2a9112924e62dc9096926b24d45c4493782a60e2c17597af0b590dc6308807d126e31540ba930f06e2205440085b1036924de2fa88c5112a499c95d88f1186924d65648c0b0bea292c07383f70b6237ba496c4a90a29249e4328abc924717d471b88c4923f16ac3aa951d2a6908b63ab822c923756dc113807320552466303950503b2010c48ac401155a025c929491184662eda363c6e10d8d20e641c930e91e7210c4794905870e219a480c6051a5923fe1c3816e90cb54e49628dc08f73015c07484e5900e499c03f83dd0c0649d40e78e5b028200c43dc44238f561a1203fc42309ca01fa211c865084523d6369943691e30e2cb8548eb81f249a2474c2cd107d23961f7965291c3026c00f407f80fe108a46ec609037e131c30d8e1109fa17b407b80fd0a86007a2c9c3fd0c3a164c4e7488192762172437c0bf01a2007a433c6db1ced01fe4db85a300fd21962d189b68b9f041c4b945a787d2554a2acc165052901fe03f85591259164e47e84ec8ab326ec2118559127a18742fa859311e223844c283fd136e07bc48c8e1310fa25b444a851b0c5614944d345939a4223844c245598376184465544ebab220afc99644e78a86060c0b1948089c733c407cc0f901e6007a24ec0f92bd1))) (q (ReplayFast.packedGroup 6 0x5dec9bf806d0e0e441c217873326e605b4a43470788c6186c377900d0e0a1ccc38484b90e0e3b8c2a097750725413e76c9095047641fa811c61b2b6e57b48274fad8cee118c0f18e111fae273c21e96a5280604747d694871bee59bc2c785f51f5e3694034950f1f2614947f646cd88c644ac3664fed95762df49b08c4c8d9b1b347f64c21a9e257fa33bd02303c60f8431080910f5a364483287f726fe01b4038806f2fba41ac29585250c3657cc21787351c0641cc33b96711a661d5c61050738e6a1ccc701828f2a324db2835c62103c6408c04887ad1b220f843fb8ed9212a41949bf823b00de41fa832c3fd2bda0e4c20b504f92822d840379392a097192495950438e3a437a811c0910239400e351942c9fe315043bc48898a822222366c61b1fae14549f2858d0eea1b327f6c61b0a2a4f949de858c9faf118ca1e417f830a05fa7e3c61b0a2a144c9fe84cd2b4122263b988889f5b186c7088513099e5d020c7d3ab01b2063a7d5c61b09da060c14a4f93a12a436c11e907e9de35ca4148418faea2063a11bd14d234e08dc88f4ebb9d763c947c991da8f933bc485d8fcf0f923b627d4c3d7160d065e0cb8eb11da606a476d4dbf8c8a36fa046c2612d9e023401f968c9d7f3c2c0d18ebe9f4746447cd92250e3a48b27cdc7190e46489a40fc1c3103d3e6606c96a29f27069c7f84f5da5aa56dcab682272b8659ca347c68f19a93c9e7fb8f3b0332413a366c6cd0e213c3ebbd97dd02d9351e148868105151d2e2f2861b2752351c12583c68bcb17943a583c69df317a4b53824a9dc70f8420b83b52e320a326a3c74b0b06161c23692e499270b9c0ac8c9299e3126c2478f2699a337049714cab90025b6a100c6b90e0d078e0f1820117b731ac58c96ef15552c6e3b092c71b792b6e25a804109752a461f29280938b1c34ada46699cfe0d5211fc0652f0d0806334858f03c60804bfa8ee32bda08fa476ce1101c65ec2472c4fb08d6509a424cdbd148d19a677c90ef040215622d0c6a50d3212ea2a6c44b0d0619a2156c3ed16d1080610f82ad0bee210c403980d109221ac1008621138a049cb3342938c42592a100c5a125c20ab410095ed079e442c16e840c840357b41568843100e495c0a985f7301a028c2d08f5d0a9a1bbc27f820129d20e5414942019c22111c0838295040207f4add454d8c421ec415685f71086201cc069257109221ac93381e311ca153409390a28a9b18ac2a697a68b434b5c15683cf2bda442c2d0889f1096103420582e305960dbc5f045a1abda442c15683cf1522168420588ed06de316a548d4890c421ed46788ca28b432a4420683ed07de168c5ed42ad83c616841568f5d0c362b6c58d870d11864034a13906f165311ac3604b1b912a499c6a38f9295b718843da8f0e8b43078c7cc85f5055a2254933889324c63d742d0846315b62ca4130870d0a2a5884369977895b718840f18adb19a1168631081e31f32598c156889f1096224c9318f5d16362ca465585a09f2318847c84f9983c60ab444f884b25ae57b457e82cb081e0dbc5874f939a162bd27c8c5bf21b1351e44f884b23ad2ca65718d8515f92b6e2978525165116866a38b0e855b17d42d081e31f223e4c56d852f16663e64806870d05593e664a28ae09f273e442d081e3166638440888afd05960fbc1354adb8c5218ac3088ada9f23078c7c8852516553e460f194f70c5516860f18b23166614ac2d04e3b89be38ea7c7cc3322322a6a08cc5f702313d96a74828e9ebb3d947c78f5d1c22038c31085f50dfa1ec488287031c365ec47904f5d83c618843d890e51eba3c727c7c6210f623dd27c2c2cb04593dd6af6839106d242da7b2c1e31e3a3be40f190e50a4a5fea7aec52b13413d3e0b587e11fb10ab657e82ad15c53c7678e8a469e432e0c5ae8e8514e1397e0698e5e93af06244eb4f1d93de5d1c5104d459e3a3c8423c8d449e43433c2498ed69e3b42e485f84871da93c3e16e90a293af0a544eb4e7f83865c0a50fcb8324aa31aa472cc8f166631ac4728c0493af39fc060801e8fc31f844f589d702b2287a780c4bb096e3bfe33c84529df70fc41554ef5a69a42ca511c38714453bc651990d89dd30fa40ec4cd38c22334a74fc079036d0da61b48c1295230b8c1658e9e86d30da45484e9d831a061400f4c199a162d3a548c38706f62a42609c369153a0e0460947038eae1d5460c41e38e06078c2fa8ee31ac2156411fd7a30c4e22549338a311a16291a0f1c6210f621c0c0f18e9d047d078e23181e29d3b18843d8870324b63a748648a41148e10d451c41e383c618843d8870321de15662d185b113ad078e31087b10e06078c11fc6fd1de1078e071858f0e0617d42ac81e3017a18843d883e9047e076477485d30ba2597a0f1c70302e639dc0f1423f8dca01940378ee5211a08fc85b8317046a41d2779c9df148e2a4e510815d152515662ac86fd0c421ec43818ef1a69a4412549c9df148e2a4c510455987d2075438185f50b1e038c4b185d30ba21564774876b0b1a05cc0f1c1e313fd15660b185589ddf0bac1b04ee99462277c5238755070e47a2374c6f10dd2008273fce7f003d3b8e51889df148e330c513439f873e3812750cabb18ca34d464745558eaa155274fc5a318053a761f488a10cd10c3e01a830e9cef02f473b4e9b9d22) (q (ReplayFast.packedGroup 6 0x1844314889324c60fdc0f2817319a6038c86c813d212a12a40428299062a41fa86ad0d514e144265ae974917193ea61ee8fa8915f1bb44574f91a6223e42881d2bb16b94406587936114c143deac88af0929318ac44a8a8f15fa43b44a483df17b143b69338afd2b2257045ce8abd17b1438e3108dba9567147429185b115654356571894916b9431e5878ddb17553e6e55a843515853a86a878bd89c4b2d2c6ed8ae29a2327bc50785591a21237e70c89ef0166283a20dcbe326c22d5a18fd0a116f9077618f81dd08363a822b9c19b11bd0c1e1c38306868717dc712431f89a20c7a16dc2db022a0d0a0f1c57303c5324e3928f9a863b0f54649430f863a0c3a4c2c7ab1309368e2c88da288b31a5422c4c2b87f230aa556c401155942d61c28bc297df165c5f742ad87e20ab27d6c08d0435022e252808a81df019407744438cde110a1dbc115076d38ee950826107f61b441f08fac92870f3c4a14cc187e23302498c3751261222e1f2888a9023184c40848f3879e23fa18fc31f11e6077471a8e3b214318448274f4f913e212c7714e3b9c6a0e1cbdf8b829c6b0fbc1f88b569bf734545c1431f91e637ec29281dd063e02348448f4e863f18843d88e35020235848858387063e5efc599431f870e17cc71d831ea117345463f508987de286a479c1dd11e629c41e88611210f219456148f39bf614940ee86210f62277c0808e351ac22984550885111e5413e2fa904ea0f316c41c383f10bea41ce1e8816ea0d70f3447f504f87a223fe2d888fe88370fbc5fe41dd98ca37ec0ee851d18b907765ed85f51bf6106c63285252bb22a94313889510fa499c5b98bed146231ac74c83f72b221d541f38def176a4cac07180c909b63f5c82781dc88372f6c31087b11c6a023420d505395ae358eb778b6a8fd323143e1c3dd0fd2225236fc6d92ef11b5e16f8d628153341466280b101521b5c36f87c2a09f054c2ad4439879e495c0cd960a886f10e421b87c29eeb0fbc7ba42138db2084a3fad32b0eaa30f2004c7f50011400e1f2839515793d3e507941f1e9d172657b95910dc21724a8d441b883628c27ffcddb17693fc61ba949318d53e3e1e6966c9eeb0afc7a7c6e104253bae1e885b1070e3baa771c2c51ac53a3e7168f8e9cdf0fbc15f97009c6b10c47ba4dd18202348c6f483a9076a060c0c488632b6207540fe8dcb807a04d2680c1fd09d913ae1e884ea99eb03dc3724b91827604fc07e808e886318742738431018602dc07c81fd03d910c630e84e71426138c0fe80f90861284e1f3816503a92646b528ada8e971b645ea42db8e962fac16d8b908e970b3c1608bb28d433a3c5f64431a4d20ed47378cf488372fb45da95bf18c90d0e1718dcb05ae2e6a02ec05d1c69048e0918ed283c74e24350408d83c6106c046955685e70984179408d83c610f420d8621011a1bbc731899101a6186c3868431284e4034a058d010685023604681e3087a17d420d87c90c424b843a58a1304960d0cbe647c980a61f243684abda4ce2af2412d361144d106e04681e308365cec1fc83fd0bea20925f8c3dd10c9106e04681e30bea2fc420d950f104b37444ff441b97e2078c20d83e1038218741fe89cf2bda13b40f784172b6e060c77187351cc649fc412820903f23ebc1474ee39dc610ba366cdeb2475106e21e808d03c60f843668f5d07f2106c3a4838b12da3d3a735c24f223d1d267ae861b128250ac1a5858c8d9b023431085591cd616fc3a484b30d991d2604686210ab239ac2df842f209e4e1c80687489cd7420484b97db047608c43618edb20d2118cbc380651f8d1b36992978700ca019c3664abdaab22af218ac315200608aa6e8ca2713be15649b04bf1811a3bca5dfd2eb1ba20a323a4ca4f0a462902046c1e3011a555c3a44b2984aa08ec8af499984aa091c89e468f8d1e32fa488cf4320a606647ff48598e4648c23a4c08d2146078c1f0841d07f20ff40499675211a5d5cb4d823b1dc91b2639d87390a2a19d42318b288b133fc42c446778d921a5c42c45e587f2268a179c22105e61f741e342f78bea4d82046c1e30cee0fec13083e10c424a8496b808d12224afc73180d313320f1c17b82f106aa2fc217bc3fb1222398c130899924fe0f841e382f70bca118c3a4499992224afc069826107f6070c5df863c85ef0f1c93f82f692231bbc3d6408d8cee4b5c0f18621076e02343d6874b8e1a39ac08493768e93186c488810f25ca16343a492a70e9610c2046c1e30cee0edc310824b068602321dbc053076e1f263698d0686874a8413083e1068626645f883452be61434218408d8cee078c95083fb07c218843e4808d1b220e4a3e4c1e30cee092c96b92a107f609841f086211466362c835927f27e602346e887c8a0d70f8412583fb04c20f1c17bc5bf05ed39ae231861b07f609841f0870d26e65a9c9bb84311df2178c08783c705e64b943a587491cd5244630d937712521c3cbc193eb0b190bce179822312211d2e97296e70b190bde30d874b0bca1d2417b877908d616123e4c621146616fc3e45023a5764cac5acc75516b1403e808823b201d3eb6188828a9dc75e1c992446988d21a642c447078ba24efa1ddc3bb02a2198233bcfad204610f433b806501de5e1c8b8828e8cef078c21e8fad204619dc23183e10c4236443fb90652fba) (ReplayFast.packedGroup 6 0x575c267875e856f0adc1878b72943318ac2d78a1899eb33d41878e250a46365a712c1dd171a365c28ec51d1431365e534862a9ad3207c0b64d4787fe06fc1f4826101924a6c6a389a3046607fcb204cf5912a499c187843919ea0772688c307170533d62f99065013f06fc1f482610192027c94d80350da60abc811476581ea03ec00f430f8be618447278765061e33d4308889324c64c3c62d889f109642d267ac30f0c22224c931930f056e310a3fac6111126498c987889524ce1fd2187c30f1737184483c430f88720adc0ee8cf5112a499c1874a3f806a0bca42ac3ff037e0fa413080c9146e268c6a389bc861f0ffc0df8e992b222ed41308d69061e027a1a1c3cf147e0d0cb0588050346215251fd257079e0d0c0d4960a88732e6c3b28a3f17360adc21c8cf497370adc3b28b9b1a2218843da8b5f872a2d7c85b4d118c2233d4449889f24c6212c9878c5b216a310a67ac6110be6393a5cdc1dd056e1884b3187650f6a36a41578b9a8ecb2bac0ee44399126225444f9263100e212c60b925508722bc41c38764982f3ffc58c4bfb9bb62ed4b698bca95d7040c386813d02762bacaeb83bc8ecb376c3b28b1897370e5c85b8b9786fa4e7252bc3fb14ad2d6e03c813c95df0fec4eec7ad25a50ade15b81dd07f6277452bc43d25a51b8e16a909a856f07744ee81030e1a5104b24813d056e1b8ca43433184c2295c1984aeb82065922559d59125762e9a52bc0c91c75271608189c4948b224c44a9263100e4c3c8634a3f971a38942918820943328645bb4a338be6189c9888a1982061c34b244a139c5a376c5d34a0d912622549318807261e38b460b41cdae2260045d383dd300216c42f988c526c222544039267039a49b40a9874f1b0e2eaa4fed10111e22c224f6c0a31c7527760ee862113ba1eb4aab953107be191c87f86d90dc20bf4b888aee93bb0774428895f87f6040c38695f110c304ec09e803b01bd21461fd87e984c255323e9d51d25750f4e1f9821907a513a65c683e309d22e0a32bc415078d17865c18b5d128e2da22e5c17506ea35022e4c4fb0e7108766ed80b304390bee1ed86e11bb602cc402880b12be20ec41382fa86670af4bbf433187c6032404f955f2c4507e6103925125b107760fc8bfd0bea0772150c5f7165507760fc81dd15750a662978e330cc907760ee829903f2186c0468a41178a384c160825f07b65f1c5be96f101c6323caf688652a7231342e588cb07e60dd441d88290542548a18ac8610c8509f612f82c304f90a660ee8d2103f209e62fa8e1316fa18447f68627112a499cae0950f185907e60ee85f30532148c29281f904da09e41998a3313ba28fc50c86470fa6186c231980107b6097c46588d513da498c43583e3062a27f41fe96f1148a515427695ed1b2e16949b98c5b045e43a41f990850af220ec1988004866709e414c8525143609e40fc826d053214942f981dd0c42186c88792ff3002232c46a846313de498c43583e3062a27fc1fe96f11de65154af68fab0cae174c9b98a13228a4a9c27d803b0b061ae42f0427983ba17240ee81f905321474690825f0be60f6cac888cb11a22354931880110fe1f3443587e908c60c545348a710c4e172c4288b6904f20dd42e38a570eaa548c3cd855106661ab42198bfb03692146a878f20862b18441fb81e703ca189c071817306291fa65bb88c5156907e614c852503f2023450741f983f207742e4cd2116ae2a3c2f99111118a106c44a92672b823a820fcc1f90532077469085230b922f5469085230be6381c06496230ba604ec09f80e301ee03f401e86e500061fa4bdb8a6f17023a145ad47e98b1e35e455945c98a462b3c5c687e9167d07e614c81dd0be607e453f85b11a422d2c9b088c517562254a8792672b822e9a0fcc5f31a4207e40649623027604fc70d80e300ca5edc67a8f2083f3386c0fc965c865f587457141f98a3a17cc30883f72fce37bc313817301c6225493388512b822c8c8808b092c92346c4bc81f90e1253ba14cc32f053202bc2f985c885330cbc14c8d10865f28341978299011a29cc5cd86d928b62254933932b0eaa2e5a506c1dd05320cbc50695bf141a023457583e317aa13a45e54aeb95d6444cb8e85b114f9444e2d88a5095d718ac44a880724ce5b0457786d926561d545754a0d811a28fc5068d11ab22235443585590c55283604689cb28b62254933932b0eaa28223e9d59114190cbe1978299011a44447198f90865f386c86c81dd0c360a6404686210b1e0cbc3e983e32de251542df95ed0baa4394b538733045e3e4a3e9c62b112a201c0468d112b7e574a197c32f0fa5443eac88a0e865f07741f1861b0532023431085bf276e439419794552c3e4dccb1187311e1e043425781f88fa7163c3158895100e0a6404685f3221e1f4c7124ad1815e2b42887c2991a2302346885065ab222d2a7c8d59117390a6670d81dd1f220a642f9862b112a499c887911320ca10c45388b69170656441ba8755169642a487080c90636588a832c3e320ca440a889c1dd1f220a6431588951a42499c57195351705443e315889524ce17ccaf6950f22050a668878299222316c4547510f853218440ef8cd38be618a444a9267151e106c95d8ea0853317cc30886291126498c1fb8cd303ca038c0b98299062b163cb3742998be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106c307859d0c4e225c400807d04f20e240da814502ee2da41c588f1073e2d5a20dc59d0c1e189c44a9267112e200403e8389028a06d40bb910284cb17cc15081cd04ca086a19dc21b110e289a132c60f0b3a189c44b87cd0852288413283fd1cba543c5238363144e1dbca9e41cd8542073419d88df0a4a106c59c8af10c1e2bda20dc8211bb6072c5e5433b8be607347d6859d0a4a183c312889710022254403833b2d822c3c13cc17904f10cee0e68fad0be61674292860f0c4a2254403833b071623c44a4839f87120b1c8b2433bad8210a458441cd8be60a844f78a4b1b3622544038ddb039a283a132c59d13fe5f3451988f1143507364f78d9b112a201c7168a21112620dc1f089ef25522af450d836307160cec5134145836e06d40a98173084d006e15081cd10a2006caf58c6f18ea16742918265028a4c345da4145abd631bc6f481731a460ea4bcf8c43020217cc2918623112a499c43e8893110a2604064839f03aa31ac2e684c109861b6472d87a102a64fb468e855307361d4c0278771028a10da1cfd26718d6396c29f839e84cb0a840e68851003657ac63785f318ea2dcc6f6839904c9006e69082a10c422bbc2f9895113ba148c00d859d083628cc274401b9712006c62a49dd98b6329c5c6859d26c1254631089508fcf1674b9b47bd8f7a1f9a4a8c3f913b9214642889510b3a348458c8d9b112e2004bcf8c4302f23fc24a8c85105423762428c1cd0be60a8411488510b3a189c4a88895163231d49338ce092a308a44a889ed110e2da24f6c5f30b3a189c44a88071bda28cc8808a45141a0e6420d89ed039d2546114859d12a22e34291950f21a925462f9859d0c4e225493388071bda0e6472d8b3f1c5a543c61d4851845217cc6538c6f16722e246ef8893112a498c403930f1c5a3154a878c34903707b45ca8134856f100493481eb0ba20ada3fac0ff1036379219dc1790ede0cea15bc49d0302218c4478135007a075a0e6c2b725ae17cc15081cd056e2144af585b10c4e225493389fd1a8e28dc36987f516e5214642880ff053a37942e894872582051c4318067027921461fd8e5d06c60cc42f9822910a216743138893112a225c9319267100241940bb8e31036a038c5ad485184520cc44a842b78542188415b85b110a127f6ac88bb490a31ec471e42b7839a0a8469085f30c4208a4428859d0c4e225444b926710020adc4fe877b17b6106a509c76f16d127f62f9950f220628cc7c842b7856e16e40c9901b136f05e40bb8b6890a308a42f9885112a326dc2f98621158a189a36fc0fd0dbd21461148621158a189c44b88010fae0ade064962302a60fe472e83631d3e04fa0e6c2b70542073458c8d210be62ce4571859d085227f20e6c2b70be60a840e681c1080603fc42895eb0b62189c44a88071c5a305c60f826125ba230c1f28bcd03fd214669081cd856e17cc1508229039a16c43138893112a498c4038b7318de37b40bb83992232287a0e6c2a1045207346cd8895100e499c2f9885120ca284c66e8a44839b0a8411485f310a216c43138895100e376c0e68b468faf254452b42b785420adc3bd8cd316721f5c5874cd385420adc3bd85f319a61b747558895100e1f5c8634cd38be6334c6ec8eab112a499c69090031d3137666908c6e99a71dec2f985b10836295c5edca330fae2da252bcc5526c22e2215bc2a1056e295c2f986dd1d5622544038c172a1e284a36ed801179d0ade36e82b694af2ce458c84290f87543c58446dd9a422f6a15bc5f305420adc59c8afd14662b8a15bc2a1045217cc36e8a6916e6374c31383e116ba0adc44a46dd854208a42f986dd0b621f0c3134a3387ee37b236ec2a1045217cc314889324c616c45198c6f0dba2fb2519c5f3045218a444a88071c5a0f8466983f71bda30d415bc38b15790a8615b82a1157515ce2fa913486870fc45be42a194660a8218fc3cf0bee18441f883430c4e05bc2b997ac8543077415b8c6516fa0fc418f41dd856e077455d427980fa5e3a0eec1dd25ae077413c8a57056e2df415b82a103ba16c43088fed1656374c4788c2c99eb2314962866496930b54bbf427999ea077413c865d169133d667a808d056e2f1470983db0c5622549339539191d33d60ee865d04f30adc13c4b49abf64bfa559c38d23b528ce96b81dc856f077496b82b68a3b0f4413242b78a3a0adc53846df810a04f228eca330a3a184415b85f315562b3c6ef889524ce1b7a519c51d056e07743088acf1bbe2254933862115de3384530451d856e1474519808d1556277c53f82d7079a3762519c51d0c220adc0ee8aab1c7228ca28ec51d056e023430889df14fe149457b451d83ba0adc3088a33112a499cac88a7f07c20cc49548a6088731b845a442b7856e147421c889524ce0adc046906488730adc04685f308722acc2928cf49b2f0ffc9ac4cf58c2228c450783f120d52ace3108df508730adc21c889324c6184498782b7011a33d444a92670be6543c5594cf595ee2eaa50cc9e1016627c228ec51d0c225e8c2928d968a3b17cc31386290a4a156221cc89524ce0234292910e861f040ca4742b783ba0c3c15b84391c66365a21cc51d14310ade21c82b719ea0c3c7128e338a462e32712c2ad1dd510e615b8cf5061e10e40ee889f10960ab442e8b5d0206186c386958d2882) (ReplayFast.packedGroup 6 0x100c421441b951e29fc20d8aaa82df10c40b7441b8bfe106a271c3631579136628b8515099e119c37244d585d60ca2261c0dd015e3dda260c101027510de2da9654885b1c7c8794427a3ee48742488f3c86e70dcc54e43bb8dfa43ea101cacd15760eec56782030c8e1b643718a7e815f109c05780ad14a1109e4e380b31395080e55d8acf085a080c4568a708407080c213442d885a1b642ff8203084e54240518a8f13be0b3c5ff442d84061f2413083fb07c2277c293971d14c25424a968e5d019e3634ad6442793be5c74530420395762b3c10186d92ac629845478ce10a9e235405187d124ea04ec561815f1536543c55095b71c11080eab192a106c609841fd86d900a60f8453083dd19c2153c46880a310664afc71d828b1536080c14387572559106e15f83ef1bc1100e93383d12a722ada1ddc3bb159a2aac55d8acf07a2396c46b884b19ca2a3c20183f114e2549c4c589df074629fa201c5ff19f244d44ef956314fd0fae684925887971ebc87f43bb959a2aac55d8a61159e3384b8e88d713be212c6728a8f2a4e339c538421d843a38b2183c3070b864d821cfc17902ee2d8a1cdc30d1cfa064219bc33716020574592433782b2056c61342f38bea0bca183c3f50ede05c2179c01305420bcc6488155112a499c6858c8e85e7004c63282a1002632440aa88970f9a0bcc6168c8f0eaa24c4a878c4c85e70a840098c9117de323a132c26510090b6e02192788577137426a8da684cb221494141cd900a0734404421d82b24a8a104c3dd0dc2097c10e41cf8e1a27620e6c87f03720aea0b7c3e9019208240e741558c1e36da0a2c2db145d04161c587fa815301f4b76409f82f205dc4fa401b8c423492009c01b013e0a8408a821b0a4a34c444f884b0025027e054801b0be60a8404f8105028a183c2ce86271126227c931884b2f16055496b8b4b1f1e2da20aac60f0b3a189c44f884b221605bc5d58e6f17c5051662a8bcf06da0f340a28f75181505164d38c55081621049318d6719b504162f98105028a055410d8a2702df183c2ce836d0c4e05bc449839b106e24aa0aac3e901920554307859d1bda189c44f884b039a073eb5c8e0703aa17440b180f91035073668f8b6882ab03241f48c55193a1f5c1b685a52d72075468f815302c6211465584e2820b05147488104828b0fac1f6910b055a289c13087f4820b17cc082860f0b3a41ca082c9591869027e054801b0be60a8404f8105028a0554307859d0c4e224c44a889f24c6499c425978b221e073c5a58387085905565258bcf02aa07340e7c0ff053a12746f285d10bba0604380875e839b0f342f9899f11fd051604f85f3028a183c2ce8627112a227c933884b1dc63e420a2c5f314962f3c4ae815520d50416150801b0152027c2f981050c1e16743138893112a227c931883110965e2c0a28a2110ba0e841838a46828b05140e680ff056d07365ae885d074234420a2d79f169639bc5ab4105813e292c5e781052f3e267a082c155079a17cc47f409f8be60734307859d0c4e224c44a889f24c6499c425978b028a027c4ff8ee30dae286c0828a4e813f082404f81ce841303241f496b912c6075424e85d702c6198451a41cf9dc62d5a0a2c1cd0be6183c2ce86271126498cbc5889524ce073c10489ff14420f2cba487a7028a293a104cd4710aa03fc88441cf839a17cc307859d0c4e224c931978b113e212c0e78a21211221720e7c1cf10ba0fbc5d28c04839f5e7c5ae41cd9496055464e8761113e212c77186d71816351c6534155af3e08a2054c01b054202a408a821b0a4a34c444a88072c9a17cc4088ae30b3a183c96b82f315f902a6150801b015217cc0aa860f0b3a189c44a926721ee006c15080a902aa17cc307859d0c4e2254403840517f5055636e8b38815317cc05481550c1e16743138893113e498c41b884b2f1607340e789ef15c62bf45878261080603fc1b683ed02f20accb8f8217066d073e3138895100e0f3c88c88f307da31420e6c60f0b3a189c449883707de07341cd83cf12562c3a0e6c3ef11fd055659c89a718aa0db447b8c9c8153073413285f30c1e1674313889324c65e2c179889524ce0bac0548ae315fa38741e887a70da6398a054c3cf0be6183c2ce8627112a201c0e780a31126498cbc582f305d60f941cf80a907ca09844e98e1c81530f942f9860f0b3a189c44a889324c65e2c179889f10960e0c1cf83cf100e073c05186d108160fac92b815502a606e444b87cd24ce258487697a70f4e58cc3a884d904120c4445882630a7a19541dd804f01521db435796fc873f4aa45ab42f39e9e189a132c2eb14962ce418f8b8904ca302c70e80ff0c7d09961f78d151939073613285f3039a183c2ce8627112a201c17984271126498cbc5843711560e7c291841a886f2b8c7168b5c873f09942f9860f0b3a189c44a880705e6224c931978b113e212c86a86d725c20e7a213ca210e7e27ba20dc70d073f30ec39f8b3e85e72f6439f8afc839b17cc61a8b39039a302c716899f101e235cba492e1194d09962f983ef039a183c2ce8627113e212c42e88f31611073661a8e651671004e1c18012828b1b4c130840107d206fc94d828d1cc602f417983c70566042c5db401b8036051431087b10542086c2ce86211c79051600d82a1039a086c13285250be6)) (q (ReplayFast.packedGroup 6 0x2b0c2fa81571576149426b415795861d5492d860914fe390cb6681532b6503961fe838b14da57a2052c0a501ca0bcc0ab808d24b6086c2fa8155112e2ccc3e687551262543c587415785e60f7c31081570b82171c307837102fa386c4f78af116660b046c883db0eaa01e4a9c88d111a6235443f87f110d615446ee84331646384480680e30e625c54095415787fa24d4098c13115e1039605282f30c420394046925b13de0b1c64c40e585e60f7c1fe81c102ae386c0be89ef15e217d4599813105820f6c07287550b8e54e429588cb11a22c8c414887f1c2240342a880e3040e1bfc384843327222f340fd83f32b1e2c3c2eb8c2a82fb1824a43859303b5039673d80e513622ccc1ed8e2b0c55055e17986210436183c2ce85b91d1603944d88131937e2cca072c9b115e1029631087ad0efa2cfc4f7852f059e516c44c87f110461f3c098406380c602540528d211555029604a80631a4201feb778c6a80c7018c17982a10bee277c55d8ac90a4a183c03dc629112a201cb604063812a07e415184d11d4e086c6b28895100e018c42489de80c717dc6b28895100e499c44b880104f2227c30781b904022aac4868ac307ba341493a87a50f4e14fc7028031014a054c0ab874f0eb61d4c36a8d870f82131455086430f8e01fc03d80e502fa115c0314131826201f4359838904b60a7c3944279959e31d452783dd24ea1e940a9874f1b0e09e462d42a3811a0a8c5ea8bcb141e29fc29789a485470a8c5678e4b13bd0a8e1518a4f148e199495583d88547392cb778ca283f302540fc821b0c1e0f74753908704030f742fb8d65112a499c3d2874f100e49d40a98897100230dc6358a471b0e09e462841f9811a07e453f96ef179507e604a81f913be58a456141f98382187c04681c72dde31ac523885507fa0f7c16080ab100e22546ee8c7f1c22403423180e303f21c143848411179a01e410084fa812b02541518bd881db0dbc46e409585461f8c04a80ed0c45025615180950c470bcc54d40ed8d162c2204ac095079e17dc1518a9b186a05549638e8e812b18741e782a30fc604540ef8101273638449f786ff012a2e9c06680230c464e2407684fe804703343778cdf00450a8e3f182a3110e23fa485c77b000a2f8c3b78c0a910f1e342c8c59115f920ee4328af48b232a3cb778c048b17162c2ce893c8b172a1c2c88a88854b166c2d18b2c8547101431087b1058a428a0fbcbcf0ede2eaa0a1cc910ede3132076c58b027102562fb83ef057e097c7378d9d1082210c4148143100e4e44c06809500620a8c15281f701d9050e0dc814310751f8e3f18887143523fe1798a8e8fc7221c3f18fad0c1e0f44479c86518091f8e5ce82d70fc523763b78cb4916330b43708ba6914f1ed400d4887910e0fbc4538fad0c1e413c4ef48a7880a221ca0f87e2910f0b2c3f1c4050fc521565e58e571665139e15095e109ce18843d882a10c420a5470885bf2622467a428c5f71c5d213e06686ef1c8a008a3b1c7630086372a422c3f1121520e6065813a84ff1b84059827f2b2120de1f1979484f71eb413d4309aa921d740af83088f730fc497b88411086498c0f387b903c920d61f886032269173630485cc9063100454a48219a4e2f1a3f9c8110fe5206e4a0822b00de1452408c81119e2109a408c489092a125c79547fba1d23b7c0d38fd28feb3f447df81a11d61120e79e920b09063cc23f9cf291e751f5e03a81908f8b021c042801e8f7b19f46a74799aec647aa3c0c14726ad1dc6bd5884f1f820684759476d972a37a23b3c2df19511d863b082df058a30323b0cbe9059231c23a8c781000903b602c87bd01d91c062af85670361009638680248dbb03d4af846af9cfe031a0f5c401093a07ac357813a826b4e84a0081348daf0e2c17594770d7a371c34c85028d5f0604063463fa61e20e4ac388130f0618fa2e6c5cd1b1119860ba83750f7519562cf8ac48c7f20c418e46258c3639fa311c1010c3e4fbc0f1939a8be71dec4ab8c588bbb0e1c45345cd8196131c46e89688aab03f400f426383a604d20b0c2632af5002600481608aa7118c9b989b48a6b14fc2aa44e98a7e1fca261c1d3296204fa101c5b50969044e1bf95948163187468040af84062b3405880af130a044c55d440395da145a12ed3a72f4213ea10cc7ab2e79044e3d5973b07f20ed431c973d07c22a3c5388aa11586243c5648f5d0b6a2efc7cd821920f502be0588acd04060974211840301ba1eac0578a7713aa044c52c40af81622b34101825d0846100c057853488070974211895e84bb2aec3d5825d2a8e130a12ec25d14fe2a3c55082bd04324bbc83b80792b6e04f212ec7ab12f20fe496986fd08060974c008a7488171ce439d891726e5100e52a825d8eae1e62058c203080602c412e8aaa874f5d84bf4425da5c229c40dec3f1070a5efc56140b195762aac0588a8f0bfe0fbc4ef82cb04d62b0a058cacd0806558c5308a8f07de02c405183851bad02c61f7883515360e141f2883503720f44bdf80551286375c20586d30ea202c44218291100e400c12e8767065a0e9c0a181bd0f8a0582201cacd08062aec2748aaa8a470eb413394a289d329fc27483a313bd13a655d8aab14fe1b842ff952714e20fc4168883e88370f9c721816310c6076a201c41b154629dc54282bf25ee) (q (ReplayFast.packedGroup 6 0x509c277846b01d707eca1b402b8542023407283f70c22186c263802b028217d42ac97ad1bde189c0b980e3112a38449cd88070496291c4ef80eb1b7a16b44f786090af5050670d85f52f8d03ae41289de80270024031801301d6018c5388063011a05045a5402b805633da0a0c06301ca0a841ed85b1011a0f7c0a0814505d60e2c5c196ef2a722b8c46895e11002115cb40414585420f6c0a085b10c3618840a286ff27c2509cbee9635276e3644877414587b62e0c5b4953910560f4a0a0c9fb2f462192009c01301d729c4b0e82a12b3a2b8a009c08d169629a45c6829913fd002607580090282004c564414181d600240318b7918c218441e88865191103ae150800981d600240a085f51d4e18443138bf71129050663780eb801203ac31087b10bea386c31088ed1b7503ae07280090bea0fdc31087b1154a37bc0718e111b75025604b801e801300240728063012903a60118fac812b02545b682c507de2dfc2f8826a812b03ac07483ef012903ae53480eb006300c4333879d1df21bac27d40eb898e186c30483e7037e1884b3181db0bda13bc3d885410e1243bc27d81fb135e16fa074ca6520a62dacaec886507b65f0c5a1409595c637ec538403187ce1732004c145194e039404a806305260a8c0a28c6f059a0fdc3088213054a17dc18f83cf1b3a1034420884324c6201c0f39255301a03a407581410062168c4d58008842731bc166861107ee214459c40578bee0fdc30897ad1bde189c02b80e9112a499c192414581ca0a8c031809505260dbc0a28213073a0c7c2d18ac0873b18441e888651661084e3088b3f0bee5ec431380e3112a201c473980c828b0fdc3088115059a05142c78213079e2bfc20685291082498c0f3925501c605ccb3785a3059a263c41a87b884270b341fb839d0b46084c592439d8c2255841fb8e11201a038c37f81e7102e498c416884107390516166814486df18441b78b1707ba2194634436f954a0dba1ecc0f70a250dbe31087b701ca0fdc3088b190bee5eb46f7862700ae038c074889505420454708836f0a5243921b7d26712f60c9693d84e48547018c072809505260a8c5c686210f6e0b3485142a395ae358c532429385261844151878d05e62ae45638aa71bbe227c4258e748583186cadc429385262dcc16683ef14de34d45c042a38f1a0a8204ac6210436023404a425b85a24e7a100c4632caa3bfc25d40e581ca2f620abc6d30ccd039603180e5151e16c417981572b3a0f7c57e85f716ae18449b08627112a33245f1415791fe2d5c308820102ae096c88882a284032d5c0ab825b0b6218441b7415782ae2d5cbe18611173a0f6c479415791fe10441ef8201011a3eb42c5860f02ae0b044e68a8d14a614bc6b291ef112622543a79263100e39c493a8a8102a60c92160c15708220804046858b1f5a0f7c0bb82c105d60e2c4628895112e20046e180a913c90b06183817703262f84508852f2031055e2088201011a298c0ab89f284030f7c100861107b216c42fa88c526c2225416082eb0716370c26289e4882310440468fad29c6162c30785f502a6189c4498895112e221443e92671002135c2738535150d139e2fa81771bda1f9c1cc87a50f0a347460244d78a6a2d3a208c2010c22286c5ce828518210f664e68a8d050a29ca183c1770b620c1a160cb8f19ea2f82100ca6313e62d541008b4084b70234a87890a81cb018c12d88ff01ca0f6416084d705822b4cb778b4e85830f9c6c4815322222e6c5a78c190bea0f4414fc75511a2219443f958881cb0a7c5a68a83082216c4462889510fa499c0728af32a6a2f9a072c3e71b12054c5f380e50eaa1bbc41e94b8853f0a7c150841105e62a245468a850c1e147214fc29f05820f6226bc611063e0f4441d43d994c62a1c30883d110c90b065cd8b56853f2a0c5a688c5112a499c14f80cd17ce5bbc3aa8af32656182447a429f81ca0a7c30883f1209e2a342b98a72853f298c5aa8b410bea2412072cb4d0c22039212dc25b011a18843d8801a84b718843d88a05214505162fa872a81cb2f9cbd28864812b0514b254063812a018c0728d2117d903960318bd9053e0b0403188ff151e096c2c580e524b6286c0abc58b09ce3eb444a83df15fa332444988850c1e30140ab8be281cb039412d8a01149607e44f28d9b112a201c1ec8a1681cb096c07284d709cf18ac2978afb1b36302226bc895100e2bf4af38b9c84b7286c04684d71822096c5ce44d787be05f457e44c595f60a6457244119506004c5f242c18582348414f42c180c60a7c5ec82c111fd0dc63bd924685832a3c2fa862105820dc40728155112a10443778afd2e0a0e2c485445782a658e2208c59d0c1e0dbe57e8a1b2bca2e72072c51b01ca242a160c3df02fa1642151c9cd14a65794539429f80c602545f64279815a02ac5cf425b8a5e32ea100c5b10531018e031820115362c24103d6ef186508060318a9b012a018c60f82f303f3187c1f1886d0b9e5bc20abc53f02f21dbc2b540a58ede289a031c09500c602946908aab05e61e3458c40a580c602540528aab014a2c6451882f3154a055c04686a109cd055e0ab8c752bd65f0c5da83db10ca31aa0abc5f5146214bca2d8299112a2ed443e94e31f5a054c29a8c6a814b02941ef862114c2277c70d815706e207760be81dc82af) (ReplayFast.packedGroup 6 0x55c41f456b81fe20e22adc55b0c2215ac15082f300362a5c1eb89268ad7006c1798a9b05e6158e1b98ac28ab70bcc53882a105e65e7c05d45598c425e7c3da839106d24dc462b43f397da0fcc62145558e4e43e22a8c3ef05570aac93995c08a6b4c5417a452987fe56d2292c0b90aa90dae2fd836a86130f54184427f87b609fa28ec3f1080d14161ef86d689cf17ec29a44e58bfa5b1a0eec3e303b9138e2c7881084eb4c4413a432f87e20cba0bec3e302f90b0607e82c082c303945eb400985f2002205cc0b902c101ee292807a850b1844142444988924d8a262c3d50989135e1bf97c082e3186c0b844c58be2057c192445788ae5ef41398f7a88af44dc490919a88930eb422443258c220c943134449820654ba21ec7352e990f4e9339590874f09241238f3c873b498c6978e1086e732346d1436b8eba552499c855a865f0fdc5f643198ac640d2185d64500c50bee46f8a408373097c0dc82fa859b348458c42ad845e4dca14fc3ef15f90a4e3b78b0e8523028422b426791825b3212dc74b178905162fa81448453131cac64145879a096a098c7b123b503d65688ad9168902368a58f130486469200dc01b05f20024310808d11e21ec4478966325a10236046802b00360f9417c800904c204c407a82672a960a842fa8229028a28dc3698aab07a21e9c46a886b1d4e189a0a2c08d00360be40048267026209841f2954b054208a407a802b14e22aac0a2802b154105161f2814514b60dac1d3426781ea18843db802b072a42dc11fc38506e503d600d82f90012023401583e504c20e74aa580f4811b006c04682f90012188411f966304ce0abc31085b91d4e363a133c01b1f5a00ac149423f80363eb401582f9001223c4149402b85e6006c1f282f90012098409886210056552c3778fad011a2a4494d925d1cc608fc3d88da91b2e0f4c5af423f918609841fd970b11e258b4188831906161dec31e85e70e9a07fa015c01b07ca0be40048261026218843d69557005608fc7d6808d2cc60f4c6d48d96847f04c400d82f900120bcc06686d107ca098414580351b2e18843d6955700560a44369823f055a428211fc6110bea2a949b082cd187900ae31082f9001204c400d82f30f5a555c1f2826100563eb430796631b52365c5b982ad209d00ae17c80090262006caab83e504c20334368828b006a365c5af401b80360a8409882f3045200aa00dc01b026229c4308802b94fe26fc561401b8b6200ac30890790056231444a92670bea006c5da85b718d500ae098801b04ce14140a9802b07a217d45c1829f047d00ae0988b72803716c4a87801b0bea4d843088c51137e2eaa00dc02b2b3a006c17c8009026227fc5a583db170608fc46a886510d608a46ee870d201a2dda11fcb832dc62d2a015c5b1047e18442fa8627112a499c1ef832f05d60e2c6e1802b2dc62cca197c6110bea4d841978b1b18a10cbe30885f50c4e2254933936116161d5422442678262597211fc131065d03a61fa8aa08037006c15080e92a1e006c17980f5854202ee1498ac88037006c988843d21c6006e21e823f05f20024206801a8143099c07a84cb0176028222bc7c5027a04fc07d80c6889317d49b096cd15cd1046b42813c881b040c70843d383263434149436f813e2722166c75505990b5e1b78e10847f18841ce87b521460b5c87785bf08e60be4004823f065a006c14b83d3276e403486b82b108b242321e9c6210f6a428c16b90ef07a616fa16bc559154a0b5c325423f8c420e743da90ef0b7e428c1ca90b7081a09441228ee5047e41d2206c621073a1ed41e9ce1100350e7617c800907f60f7c21e841c86df186c2638668846f08dc4a98dd5046d0c96b8d8894863f13dc09d43078902484a166c5f50f964caa152c25104aa42b2112c2a513320892152d1a71cd63c52151c03f26a50a665b78b292f0a469a149c55d0ef64dc4002426b9fb20694772406980d20222109d0950492436a0f3d19d03ce1c6438e923683cf4904391923882f72b6cb1a41718b121612098c2f925ae0022009c6e503a90026098950f002600242ae8063032629c42ae86210b723a9c80d817b1541055672c8ec48027002409880e500c616740aa8a3302e20fe400985f10bee17bca438b3282e3055451985f1060e31420aac2f30b3a17d40aa889510fa183cb2e8b8310ca14d41ed815329c62d2a0a2c3e507a239c40bd8a611026138c6604131801204c40a2860f07a2421a0a2caab026300240728063026217d47a78154826304c4179814516d6183c58d925b15ad05165a183db0c1e21945b541318bea28ca074c621114d004e0a983f70c1e157451981770b8635040b883630ed6536cba792f88013018c009800901d204c430885f50892189c44a926712fe49b2098c01300122ce2074cadd14d608a458d8b7e80130024009821b2b3a0bcc564402b95e22fc45e54013802600ac1508009028a567407283f71c360a842fa86111bde189cbd680e3112a05cc708926701d204c4561953514c104c630885f50c4e2254403936107be04c458d9275126e31420a2c0e51c360a8430d959d022a051407193e11c224e6c9c4846b03c61c4436781e7159e2984486805683cf17d43109361049616fc3d686bb2486488c744923f18561c8462d414587ee17d46f7402b805600220a0c4c70c36)))) (q (q (ReplayFast.packedGroup 6 0x17de0048c9e8beb00245c545f3801232a22f8c009192916c65718b392f162982295c5b10a55179e00580171b4115662ac8249049e32fa2acccd5048e3852135c26b216d0aee04b81332e8107363df804b1325072e2da85588377056c2fe85970a7e184c0dd81cd0576072a2f0c61302ee165c5a98d030f0a35022bfc6750afd173e3ce879f004114761e882c5070614722e6c3cf28465b4a2e1c67b0d79048e84781231ec516be1d4949c8b4b01ac23842739d0209c41398f788b47141ca73459d8c0e390a2c9c60526d115ee0048b3c8ae7074c09f456b8012569461c455b8eae2d622acc6152afd15462a886cd1bd6477c3c5924e8aa31d3c4388deb247a1e448f0452ba1d614ac87a452f80122702295c787000913a600488211745138e0048c84884f1fcc27184e9084e12348ff44e989323ab2273c0090dfa1e62262c0091762081460e44298eae30ca13dc00904f510368708ee10252427a1ced6970e6a3bc21b9c0090dfa5d8c3d89104864b1654150c2a12dc50c8e3d795928617184c0dd85fb09d10bde00485f285e7002465042cd80122f4a155c59505434ce4273429d801230e204cc00901310a6e0048a42850b002463341ff801230c20f9cb930db61b645de41eba8e213b41d4945483bb0024b44418b801231ca0a2c6db0db22eb208cc53f0b2a0c8a07fc59509cd03ae0048c0e80f70024526402b8e8a151a00dc1032796103416093968013006c004802b0ab603ac185807b0b1230d2075c119031600ac03d800918762a6c07f865d01d639b461a40ff80f600ac0c58009023218843d98c1f01fe156c26381f30c3e144c0a28c3512ca10342bb8e9b26222aca0a2ca9b186e30ca08cc18b00f62a6c5ae86110ae503ae0c5807b0012201c9338d050cca33140518ceb174d00ae08c80eb00f600ac0048a2116122a6c5d382f32bce201c44a870d1b36377461a900d184904660c5811900f6051454d418b80f600ac58441459f5a16740a24119805601ec0048a211612307c08c92d716b903ae03d802b144230cc5848c3b0a5e269454d407b9c36062c03d800901d617dc0ee873f100e2254313860d053a179a075c18b00f600ac57182cd005603ac58783ed0555077603d818b001229c42ac865d1591062e30880eb0056062c2fb83d5064a189c0ac889524ce17320c5ca6105ee2c3a0abc0cd257d03ae0ee83d50bee01ec2ad800901d6055c0ac832503d6179a0abcac3159213144b28a70828b00240ff8fac80f7062c03d802b00123c740ee80eb0436055c0a28611100e203c44a88d70c563a5429585e12dd626820c5c1dd001203ac10d8157028a184440788d71d2a062c2f341ff87c224ec6b241dd80562ccc7428a6082af3eb401585f70c4e2254403873f1c7e5c843f095e514f103ae73480ea828b3eb42fa873f0b26277a075c57b158501ee150821b00560dcc03d402b82ae0774075802b05e600240a2859d0b4a16bc617840d1845051607582f302ae00240ff856b01d600ac0ee8285174e05145ae428582ae168c0ee80eb0056307a0abc15701d607740158b5d050a184400480eb05e60a6c0ee802b186626fc5d3428583ba03ac015839d05e62d7461d828524b62e9a1cec1dd01d600ac5104379898e4df20eec00901d60bcc0ee96450739077607581dd06f20bcc2148ca324b617d44338bca88533a140754057837e1c3402b41ff8b9e03aa0eec1ff0b4610a43f581dd073b03ac7428923170507fe0758e8518d503ae0758a7102af4b5c00440eb8c22006c54d83d7210d03961f481bf01c9018e13083ff134607fc03140e59ae61c34031c26107fe268c95a8223147e08cc14640578c364f8408780ea8013055c072800900ae018a0abc0e5151d03aea138609098e3be473f846b0bda21bc2a080ea81cb055c004806301ca3a14b888b3282af002407282f303f2002403180e51d0a154463540e581ca2984004864300c501ee2ad82a10436183c2fa8c8f1e3a01ec59940e58012018c0728ac306e6552456488d703ba212c5558e6f24b629fa072c00900c6156c1508429043500262f8800901c9015e7428c048013002402b865b0c222c6c3088dd31865015e2e1805707ee00240ab864b0bea156c2d197c30cce1b4c31e8c1f073a2e9a0abc3f714c2168c55585f502ae156a1cec2bf107d015e2e180090c52196c2ad81150c222c6c2fa8a3307ee188c4d98c331946015c39f9311073a201232dca9b0c875d1c561462987ee170c00486290c86192e5848e851665190e2ad85a30cce1b4c31e85f5183e23a461d463d8bea3a144408c6a8c5317d41fb855b14c22b3c2d1866715561b4c4744623986a327475384c48b87170c2f8c0091e41179e7428b828b9f496c17945cdab822a6a2e1c5c30b9a03960728c051d0a2a3a2e6cd8524c6224c00489451586248c61945c3948e002454989de81a303442e745b7829605b22d8d2970009168eace855a85270a4c59c459bacd25a8a2c9d5db2e422f2a2c8c0670321075e9d0950d03ad162e82e823b1d991626081865a8af714fc2cd89328ac717440ed455985f234842ac41eb81fe07aa2acc30b0aba1562185c56308520c2c2ad857b2b3a167430785f50c4e224c931802b183e00acbc58b5c8af7158c214860f00562c242b9cb1b18650c2e2ad84290615158e00d85631535055ebe18a7f057e) (q (ReplayFast.packedGroup 6 0x57b431e86290cd205843a9866705960fbc1b685cd03fd18f6af681fd25ae18f432586cd0f32180c3e08f848c7b5c4431e8ba50c4d1886276818313ad0b2e0b082cb0ccd0d960ad81fe83fb01ec6e8862100f634840c581011ac201540fe868d0c9619941b282e72ae21c72346c68d0eb6251c313462180f634840c581011ac21f8a0fec6290ea619a41b683ed11ee07fa02ac84903fa212449d894300aa1e6405785890cb501564248d21107e250c42481011ac234840c587e3086224ec02a86212c8a241430846218c1a23dc2fb4055909204046b08d2103161f8c218893b0c4218343f380548c43250c42481011ac234840c587e308622714308879f12ce18824a1c849086234840c581011ac21f8c2bd865d0e7e0b341b682bf0b9a0bca273c7b109cd1ca62fd85ff0e5124f6462864a84c70a2cb9685ae83fb02e40808d231bd20ed40c1818903fa5a54131493b9a421c4c96b87b312731d848514937819a13021bbc3770cd124d61618757235124ce82c8f4d0332401a495c92708fe3d12493c483060e125423e8f34860f126424b83068907120c905849b090a48322edc5d30bb5244e1cb8b97122513561f284d4924726d4a02492192d6471a48ec4ad0d85246e45989128cdf407c3378ede921f11b423385ba8ce333a42ef466f83323f4a292c52520e219bc83145258ce619c48624137ad720f9406481d502c6149409b490da372473c26e8f8a92170e7c0ba8b788dcb01ac2549452826f1b9409b490591ee1bfa372c3e50172381c0ea86e500d650f247fc241247d23d60d5901a8feb1fd447a8199034e406a47acedb033a3af208cc119193523ce2ea948a91db1754a3a48e98c0a5b74abf48e7962e046459b48dd87025e6a08cc1150232328c07686130bfa0f3ca9c88cb11aa498c3e8912f301a038c47340ed81da2e3208cc8bb167e231461d80af1aaa054c08c8ac0918b1e3405748bb917634645c648c19876057459848bb949e03b6651979f01da316a456c54302d9229e16f82d50c85228e3d68c78913f46acbc491a6913322645e48f0a91332474248848522e9225e63c979c912b240c7b2442582b61092191c7130645224e4ba81e4910f183418286289103081414e41679f9a3b4cb86816683c7131c30b81e290fb539c2a341e3918e078c28b48718c0a365470b486b8c8a5112433c6052b1d21964898ebd034a3efa0aac86502aa06ac0d48eae90cb3b0482281a71f851d9646f80ab1655096e12d861f8db61b8464b44398db21b6c5a243c188722dea190c17702f22d9a07dc1c3075e07041fd83c10eca03ec48380a7082e010c06380af0bbe5a1c1c5834b0641177e69e8cb1033235721e0c1db00de01946588d7b047635d2190c9d10642002c3ee41db814e1f741e083af00a61b4c0ed432193a2380c71141db9a0e0a3467b40b1877e00d4190409d915a027403d80b107fa1874276818303de273c07c8863030e04fa0bed51d0f41027645685df07c60ff4058861d09da39dc0ed85d703aa04540be80af03de273caf6873f05e6251c14e809d1f6201f471d891b2d2203aa2efc0b102fa22b42ef85f12b7e0b322efc0b1139e22b408880ea8ac71df44a38160813b06fc372809d27e507e613a90ea830f00f401d9622820f118c25c87332d4d02c669081072f024d2c058886707c607e430f897710ca0752058c10707fa0f8c0588e83019e158c27640b187fa44cc1f183fd020e061c05e8d210436496c05792d7115a22e403680b11a12177c14d82810b2e246c7d885b9222d219e0838d2107fa0f8c741886d205626ec27645958b2a1c720c3c1db10ce17440f7410787fa44cc0c08187117606040c38b51015e22b408396231a124ec4435486fa15e3b7c0d28fd290d716e40cb838b10a9041e0c3818116a202bc45681070dca2152433c1d503b64bc4451486587fa5bc400184ec8163035405e83fd019e02c4057809910ab16e432a87f31271177e1fe83e3037e177cb7884ed029a000c1e385d7290d177e1fe83e30ba2177c40f948690a320fc32e4849813201ea41fc387031520f633c867f0e7900ce1f283c7195a00cc062882a906b1edc41a438faf8a4eba159c261020624a415983ff071d20ee6498fa30e3e1c9c92448358d86090487c482d849639fa415c3ab2d4120a62468a0a8473360c1298239048a094485f907b20c636b476a4825838e5d0a004c0092e951d8600487608ecf00243b340af801202ba1e1c009078520860048b1c902f002467e44e180121382120c009048120460048bd08fe70024bb147eb80125e5a3f3c00917811f8e00497388f970024b6547c780125b823e0c00927d1171600485c48f73002453d47b5801228923cfc00917311e660048a8a8a6700242994791801228b229dc0090a7514e600485388efb00245ef475b80122c323a9c00918291d2e0048c3e8e7f002462c472b801231f2394c00919151c760048abe8e0b002462746ff8012300236bc00916691b460048ca48d9f002456f46cd80122aa235dc00918c51a860048ba28d170024614466980122a62333c009183919960048a9e8cbb0024566465b80122b2a325c00914b9190e0048bb08c7b002458a462b80122c7a314c0091609189e0048b2e8a6f002429b4531801214c2311c00913b518860048bf88c23002457c460f80122fa2306c0091675) (ReplayFast.packedGroup 6 0x23542c787d10c721eac4b78a7c84cf0bf4103875706c6044c17f82cb01421daca8780af0612325c2ff82670b1e18e417282d48613081c3ab8363022602843b587ab0c72163c13385ef2a1e044c10680a1069a1eacac581f30c72503411b42ff8596081c050876b07ae1d5c17e82ff117e499c94a8e5b16550bfe359837f0f290bf608980a10206185c9e5937906be4e6a172c15903a10b2e10383fb022602843b584232b3a3974198836305961d5c12d931f11a21f3435987948597044c1fd8e5d06c656740578423040e02843b58c9707ae1d5c2ff87a511a21f343cb858f0b3e34fc30a8ca6840f543c1658c3b040e5674198864705fa1b8c5d34207840e1f0a165c2070226543c2118b0884ff173c1894207aa1e2a6ca8782068227044ca87829c8227543c1728113109e0bfc16582cd0af6081418482f2822717c4bb982e507f61fa416682ff11a220cc1eb87570af6044c10283a504fd0bfe17280a107f639741a6802485cb543c13d42cbaa1e0a461bf83890cd109ce17f834484df43942aa90a283ff4234118907483e70a64a85842a814307cc0e3950f02d61bf4137827301421fcc165829103fd0b2ea8787f30dfa071c0b5815b20150286137950f014259e2148c15920150286137955704e607cc0e380a12a1e05ac1ee83630c7208342c787571866056c7248fcb048e3f22139c26f2a1e07cc05795f70dfa071c0b587f30cd2551438e426faa1e028437e81f3038e05ac1b183ff082a09bc3f9926d11a220cc13986690e3a0c240af88ef040a355c6ac82e526321ee2139c0a103e609bca8787f324da23443e686fd038e05ac1b1827305960a440bf8854859707cc13781c707fe1eb4386835884e705ac2df82750f36400435a892484df02840f987ab082a543c37e81c702d6180c1b183ff04e630ec3ab92bb11a2235441987d105960c24477815f2a520b947f58d591aae0f1c124826f04c2247c53e42cb92de2b02139d50f0dfa071c0b5836304e60de4b888c3284e70de43aa891f02b63fec3938fea83e702841b1950f04e60b2c3d581f305aa0de45848b3307ae33ca1bcc01b015d0b56583875714be3ea40b586fd166208bc2d5953917de40044688b370c621f344da84d7164107ce13982cb0f56543c198959d0c8e07cc61d875704b60eea0f9c0a12b3a02bc198827305961eac1b182d507ae0de467981f286f30b543ab83d704e60b2c3d580a12b3a0cc432383632a1e1e8c46887cd2b52163c37e879b23521c9c91742d584e6567416587ab0662191ca8782fd174e1acc16a91a12b524f2c25986c28037040c00d9379118e4f2c3728e2686b31b74081937710c10b2ea8786852aae2bc41658b3f060a2c22106c20d274200fc09f42a99166023a139c27305520b2e1ff95c908390aa613986852a1e221caab8af084e709cc38987ac84e7543c139860d18760cc4ace88370eae20443f386470dfa44fa139c27302e63794165864b0d9e05dc15442cbaa1e56740578aeb10a90aa657586d684e70284a8782730af60cc4ace8837053a0b342f88757040a1b8481787bd205909ce1a5802481430284224411382260b32050c0a1012504d61398f7c81430aa427383ff1cba543c9b183ab075e0ec41f0835906b60ac409a83790142158c3b185cd0c220b2c3508c3b0db60b542fb905f147a0f12165c37d20c23f3410282ca8c2319a43dc8b490cb5173609a8733027a04ec01d8e9d078a03c22b1c13b018e053c28cc605098e32ba1bcd50f07fe4d8c1d5835905620f8409a83790b9a158c28c824d256212ac259889a8ac74d8c1f085cd0f56096a126c563049a446c1299138849b093412291a08bef41b484d8245215d17365b2936307c2543c1ff83ab06b20ac409a873309f1158e8b591dd0492448a27cc3c52051139e1ff956485530aa4a2343798e62191a17dc26d0eca0bea1b3c367034e067475243679ea20684751433d8d365752173d3052b550b2e0ac8af0845f30ec0ac88c083fb42a478c90a483f34dcc9d341898dfa05ac3f0934d1fdd060e3338285128e1d2a02ec18b07de03aa02ac05d013a214402a839709cd0176af6805d0306189a02ec05d015e17340c4896f101220cc3ab831c8313017405785cd2e221d6a0c1c1830b9901762e681fd00aa017496b8183020e1c742fb8009059e53f20c1d7470c96251c3ad41078f32158c37f405d8b9a5914083805d0f3218443be86ff05ce0d9cab8410780aa0b2c1fe861d0dde397c310405d85960ff430e84ed0c7a0b2c26385cd07fa07f402a861d030601740c4939b052a011c01d81f9020e225a0fcc16b045e16fc44c833d0c55062602e818903fa04542e6805502d618f423185772d4608bc19e864b03f218aa19ec15f1fc63acc7f2849709c508be38e872b03f30024733405d8c7a01740fe84ff03f218f402e84ff030607f430e939b052a01043fb41f9822a022c3fb405d83fa045416580550cca59141fe861d03821a342a08379067a13e402e846303fa045404887f680bb1a342a086eb284e4e6c398822f0cee017420e83ab03f21bf43a641f98af24b3c3f984b503f101762a0855d0b1a4b3c3f98f832296464c8d29187207a01748be46658c3a1e74332868d8dd623940fd46658bae0ff430e94372b1e011c9c792688c7b0b1c0fe45cd80aa18a433496ef03fd0b2e0fe805525ae))) (q (ReplayFast.packedGroup 6 0x110623984408a6311cc994445f88e6117a22ec47308b9116e239845a892311cc29840578922015a249c49300ad123e24780568a43148402b45b38b66015a296c52d00ad123624680568917122c02b4497892e015a243c48700ad121624280568903120402b447f88fe015a23ec47d00ad11ee23d805688f311e402b447788ee015a23ac47500ad126e24d80568933126402b4495892a015a315c6b500ad18a6358805685f7237c17d400188fe0002313c09d0be9179e1f485e68a47098429146238c361a32310c48b295d1846a79889480270f9c009402f805e20a22bfc72f0afd170e34e85c287e7442c1f9457d8afa1d1a058c3b1016116a62e78cb689a7181c8ea803d111d122624480568307060c3664439a4b602ba19cc2d1058a1e7a184c5a900ad08760ac83f502ea08742e0863e843b0e04184821d0f060ce2198c06d09a50cb633d959a854309841f083fb078d02ee21c83312a1202bc06589df05420cb4303852d00ae26d405d4331958617eca8480af0196277c92d8a7f05a61d5421c86db17b90a86057925b2a12032ca9681530c0e2a8453f833126f226d42c7821b05422b0a21cd547159d0f0621c83c08c1b18ec49142fb85f62f122fbc39f0a1a1cea238c69b06f3168c238427984f20de22e6c3871451172e17e8ec083fb015c5cb8397012207f2154c0670551139e033968f24e206420cdc197015d05560aa819b10c910b611f82af172d04be21684e7025d11a623495e282ab055470f819d03423ad22e3cebf0356067c81b44bd8e4a1c7c8f241a79e4e12f40ce81a71d851666354869d073d158e0fe8056897b3fdc7e281a11d6d109e21384bd00ad00aea0c85a30055147e28f80568aab2dc40bb8c6c8337066c0d1819f1d71046608c8c6889cf1c9c82144e3865e5e6226bc4df2c7d120e0868c970906426c25dd0dd0e4e43c2241c4bb09050b9684d82e52139006641d8fa30032426a25dc7210e464252241d0bf2132436c39284db192d116685690a71f3e42a42e2908e885b426421690da8893506409e443588ca301c34b839e88575e7c3b6850a8853002c0078d130321104633f9336800314c440b887700021bda204c09905390fb60ac815b17410f5e1f88d50878b1d5421443af814a292a114c61704510eb671681592acd0e9613a85bf0dfa05ac3f98009200108fe1c4823e86b3278c4e5835914110206040805686ef0d941bb86cc85ab12ec16a8056874724347c384db1f110e7e25c8d4500ad0c7e21a805684cb099488c412fa12a1c6c84e4057956a0eb418f805709c604bc198c24b26f216ec30a83f907c621b4a968609037e131c28c8e7f0b3222b45a8838b14d90c7e02b809d16ee04bc02b84e3063e1854abf858f188e54b40a983f5156a31fc3aa85fb06ea05d42e581b10b8e5b543ff412f80ae138caa3812f190d0b661c48cf2825f138c1cf812f05b21c4c51c95630c8e0cc21cfcc7b06460e7c0979509014654b416c8713147231fcab187550c8e2eec1d190fb07b6234c18d88271b8a565a1d1d5910f421d545dc43318dfa553c87d412f86465424051809d05b204bc63d83fb2a5a092c0df85ff066256443d087552a9e367c5dc43318a4e234c3e7872c825f31ec2938b7717e617fc09742d98db231ea02bcc5d05b2015c5f98c7f07de58da16cc057058a2fca02bc3c507e2015c591908b1569015e1e283af00ae31ec2ff83a3135228e41d28c2480af0b64643805706610b661e283f1075e0b64b1b8c7e878b0cc45bb8ab52bda0f5a1d7cbbb078a30941d78ab4878b098412583e5078a2c8c0df8d97156a0f5e6238cc318fd0f164ca8ab4877724641c68ed2873f17ec2ff8c7686630e7c1dd8b2319022ad42cf83c5184a05641c0833116ee05dc7064331956a0f14612838107762c8c0ac8c810b3e138c198959e878b543c18f439f873e31721ddc31f073e31742718607290e054c04e8b77065a320455a83bb1472320455a8b7702ee054c048838900fa5e6c75e83f7271601d40398ed708b23b3a1ddc0a117e60e24b9843af974a31fa1cfc4e3070a10141cf8b77063e0ebc48c860712fa0fa461281d7072e4abc5dd43af956a0eb64ca8b22874b0dfc1cfc3f12f7e31fa1bfc38711890de64f38e19160109e613c8a0281eb03d450c89f886e30d9c7aa436d8fea02ba1b2c38306fa199a004c0090c9619a40af871c801300241b2862886bf1c9c92641c9869601cc0e493dc86b30f743dd41c983921aa435386a326390d162d58a3a83934b249e381c909760d641a5831f868a36ca0e4d3c7069601ccb47968319fe064cb8681c912e222444559527096a24ec2f98737063e215a1acd3c7069611cc4b882d4868b32043b78c46866305cc706410587be0412097c2cf025d0c764da824a80671d5c61d4011802200ca14dc29b038e10c449e86550b721ec40ee8370853702643c887b507da188c1b683d10812210c9338d0b05350c4e02a82f6852f0a5c16282272c010c2695e831c860f0e0461d42ff9fce1c847f44113822602ba159c26105650bf64db937085cb1c5c84a42d58906249c183892b1e650b2e1fd841d075a0ace05083fb02061042133c90b073e312a103c649130d044e0b5819681430284103950f0dfa1d5c1bf90b281430284a87834d05660d8c08982ff0596081c050876b04ce2bc43ab92952b46) (q (ReplayFast.packedGroup 6 0xb0e05785b30fbe436485e84db2ff50a5658c8b3307a20c0213ad50f2aee18e430288cf027a1ccca37813084831c748bc918b091a3c2a098c6850cd1005600a8848804725041ae4015802a17542e8958d0262250412087b10045090668d88a90a05008e00a800d12f2182c13a85bf00460a548cf40b78ba2174c05b4131848217442e9813105860d3c2df8584858717442e985bf0b050906a8787b082bf057c12090bf08ea433a120c48b08fe42e2098c97910a25c3a00ac7ad12f20054361824110a2478a00ac38b10690036303950f04ea16fc3d8800d0d8623fa006c6090c0e0b3ca87813104ea16fc17582d706a20b0c3d8919f0bb200341a487750ee60d3400a80250671005606488af0b51003609886090c0e0b3ca8785bf06c60f9c2e885d30b0e06340c28863001a005474e43518f62480a188c5d10ba6513433d94bb0b050b5e1f388a10f7e55a2098c6072a1e214413a85bf02610b3e303884885870a1418f86ba82734ea41a78d78802b1ec4175861b04ea16fc8ed8015016f4dac2c14015a446467c2358015149204e47a487610a1a12341739202802b01041519203275e122c91f400d8c36003400a80b7099e03dc09c851308c6023a14ac3390c1e0af4321427daa1e0324be188af0e520f44b3287a70e9e1b4c44487b10b9108861ff8103004a1c34af8822128821d7a114c2291042097ebcf8848845315ec3f5801b070623dc17941e382d61bf47ea40098dfa00240b59000837b45fc8c4847b1e29057e86590bb08f2436a0abc07108e1042e302813d027e01b40638617098e03ee0e1976e81d31c941af40d384c20ffc1578d688037006c06089df1556087c42192671c6d0306060801b070a2aaa060c0d314e2030454d88c514c2180c96b8a8f01d229fc00d8aab057e0fbc69d8ac28183034c53892d7151e006c55580e914fe0afc1f7837b018103a60698a71126e02ba069c01b037a2aaa060cd27158502ae05795f70cb9006e32e80bb14c202ac1fd801b07c2098406086d30a9e014c3ef80a302be0a2c54d83112e15006e32e80af017602ac0698acf003629fa069c6170c0a08a44c297090e1a1eaca09899b021e03ec438873b284e1bac3ec84708157197405780ab1ce62b3a055ca8f01d2277c057865d017629843028713015629fc069810b14e20fdc07381570146385c6c992df03c65f74663881303c205cca0284c72d4e16d46b886411ab5055e32e80bb14c2341440788d72a6a2b0a055c0e913be197405d8a610156055a074c65d0c2e02ec53080af10f61eac30180e9159d055e12f82c310f103a6057865d0c2e55fc3028ac30eaa03a405180cd04f903a640c8d93266e04fa00dc0af0cba03a400d89de81d3197405d8e4b14c1034e56480d314e2184c32e80bb14c202bc1f0815707f6098407480c1198e038c36986f1102626f40298e7113462a820abc9df14e219740578a8f06a258c2074c65d01a629c456480af07f60984074870f25ce2552074c26107f602bc32e83e1017629840608cc70da61ba44098053134603a489d40d38cba37fc088865d2b3e055c0c080af12022b3c54780bb14c2180c6ff829526f216ec32e80af0c0a111c56188190eaa028c069827d84fa29fa0abc10b151e19740578901159e34844ef82cf07fa131c30c86051a1e1b743bd8e20821702bc32e84c72b3e070430281cb049615ba060c0af0cba02ec53083e1257e398c95480a301a603044098d05101e235c93687c102ae29c40e08dff2b3e217c08582a105d24a820abcaa1015e4afc069815707c209841468e630cba1814738821b2b1e0b5ca7447c191e21d5c54d415f9586057c53046a18d4217c23dec1290e4a00ba348c6910e3e1c6a3cfc14f2d590b4e16e82d317691d6e96b863d85ba1f2c0908115140a252c3ad83dd0f3e01f41c4863d0f7716ac72447b9872e2e5c85447b58b6a192a090c23f072a048485447a5847e0e54b87479f85ba0b1c5414121847e1e7cbad812101de3e7a372cc5f0dca2c423d1cb13063e2c423cfc1291da5123e2478ed48f3b3b5c23b8ed48f33010c9bc93668f174a64859878b21d51e260028e010f161e2487347978dfa0f147704795ae760f841da8ef08f23436c24990ba8efb3b7476b847f1db11db608a87f72dee047234bc7f30d2d1d9608a876390920dca3adc2c715e51d363158edc8e97185c9cd948326a11d1e9a490e08c7b045416e863c8e571dbc62d471d8e3a125c2448f048e3b3c2402b91768273045c09c807a8e3711749a3853888e74d1c23946ff90a620bc2394669a17e19a487346f782b60aaa372c62b123d1b8e49f86e32382159c8ec46e38ac2248236ed37115911b5e76990ab0342404a367c60510e2563c25088c6884b285c4f28a15084a280235acb8313f2278421289f08993132489685008153167c05446b184ea1fcc37e85bf21d51a8e2da846329311a862bd8ddb05991a5e37e8ee08413290450789ef0412286a101c46304050aae15595388d1b0fc4b1b45afad3254949d145698b5e4b7222ac61302ee498c4428e310ad2038c22a4263876a098a342c6850916123c86c4685a17a125485d46698912436a332c8db262d196e29386d90e59192e7eb931687b3185c1ec463f858a279231ecbe7058e28aa299c2c52c6d11ce23985328a7711cc29d453988e614e221dc4730875) (ReplayFast.packedGroup 6 0x1cc04e837280e7015402e925b0c120274039886d2a0a24640ec80bf11f60e54502818280e701540f880d10c320ea427683e700aa51ec0a3897280bb032c67d8d55027e0ea437c803d11f1015602a807310920f9c083805d0119026e6768ba9044d01ce02a859d018601542ce816502c625f41f39505015e07ac04d8d090c9a03cc04e807303da0484511811e83db02740c1c23f211d026e0f580f300aa16740b2897d07ce541430380af013a06fc14b818301b625dc8478d7d1da2026c0d596be83d701544be8602818710c42154055815e030c02a81ed00fa04540798619013a1d6c05182390802494c276944901c605cc2c7812b0fde20040f581b484730e3414d8ed283db0274061811500aa02bc1b28239071a01f476980ef1f5e019c0f6861d05ed08e6057809d06ca030c08a80550472094403e8ed284a303bcaf48fae847302741cb40c3818602bc04e839703d6423a061c055018608e4128807a852f28149bd8df084a3028c04e824704a20a5c0678584852f09441238915071a0a9470190608473030c03c850a8187015411c80c925ae030c19c808c818703249d080c325ae02743038915052e0e342d74239815e027403d80f304720fa44a583bb05370e0c6094239813a08e202ac055098202bc04e86fd072e2e5c77a405580aa130407980af013a1d6c76887b9072e2e5c0928f6280ab02bc02a8854852f03bc0f894710606076211cd2d71409081611c83d283d702745cb41838c0e18640f54161872e140a079c0f300ce37dc7d791d481e71864a3884ed00ca0ea47d8405d99f602bc04e92d700ba0ce404e80f280bb017419c979506ca417c27482050d1613ac0b0416f91020b32046c09d0c864b5c30782bd011a03ce14d849d056e106c07985d10026030c418408d8c86183c15e8667098a417ca85951f2802541c046875d0509041e92d8e070bde02bcbcf816f25ae169c04e8dc106ca0fcc1c68183020e0b1414b8d290ea61d7438242df85be293a301c09d0729176606c9753032113d627a86ae8b9b229c2f945218a5a148464b45c9821a2f121e6c3cd217516a62d491768b831e7402b8485217116fe8558ed300ae42922decdff0f5d0f4e1e991f88ae315c42de45a99e1211ec8c04587a1be1c6417243d3a41e11ec79f43cd9db211ec865437f8eae1f4a191ced5090242e215fc48d1dbd08e611c847509023cb211cd1f1091a3cda116c607064608b41bf87131c0e191c15f82390dfa302c5e78c350c3e24d211cd5a904720fba10ac035119a0854a0c839e857f56a46e280a10b761b7c1f78392845b08b4ace878d06fe181c70382be86470c8c1bfc22d194e551c637430982663eda182c50d073d0afe5d78305183508e636f85ba845b181c7038bcf04722e2496b895d18160afc64e85fb045a34ec1bf8c348473181c7038bcf079a0fc42c38839027a324403c80c107a630d472183ef07ce32740a980851c820c2418f8d51047242421e9c587018220e464883f10c0e381c5e7885d07a6210a2c3c587186a3bec2c38c3501c6181c7038bcf079a2104421926324ce44bc2e092928b0f03f41f74585872e5df2247c48f1e4a474c240849923924f6c8f14471862211c476a848b1db915be8fe8f43092648aa238c49908e1140e2b78503091a122c78f456fa3663c6c24991cc89af3b4c26b90a88a073c5c24c91b689af1234852448f9e4a46f424691d288f3177c2d14471a17e12343c843ef8c0e106a1f6d6612f150e8e1d1847509023cba1d1cf39091a47ca1c2c4271b5e0b521bdcee5219211ec86b435f80663f521accdb306a31cac6534349890e3b621a2c90d09ae0e8a1a1c0a3021905160a2861f17650c463c88ed885cf056c0ae8ad4830b0fb45784023a47e12649114015802a480c911848d1e91005600a91fd092e3cba00ac48900ae3d0a006c0150c0a008c0068631012206120c6d46f05ad06161808184801b005430280af001a4c141a440499dba123c76d400d804602442e9801500460b9c2028639001a181405781310d0a57b42e880490fea161c557876b0fee1ebc39a810d06860f442e683450569012600a802305ce101431c800d0c0a04c412095ed0baa05cc0c6804906c602dc18886c311b21a6c39a899706a24c4cb10435181ba0b7413b8358809318e40578197155e03843fb80492aee1cd413b810d051e281a173c023002a1814057800d06a2543c173863106be4bb43df94f328de5fb43fd83630b661b9486c84df1ed50d7e85d90bd061228ac2908c5e85cf0d44173801486a3543c00a8605015e00343d183512dde317a1a8c31f18d50d2622587bf28de5fb434187f5069e14aa180d0e5091a3b92173c605030b4324872930528de43e424c8ee48047008c00a8605030a0a5431882d7a192439423a90d6804706142ba857705ae530401142d7830a005431885d305ae01aca90808f007604ec286840b02061b0c3a4823685af061400a8605052a18c409e850d081609d636190c921f2122c8724185802a18140068275030a0a5409882d7212e436485e848d08ea3b6c866880d297a11ac83482e7069608c484042e7adbe1b0216bc0150c0a0b0e2d980ae852b53cca37813e84eb0054a878605001a17442e985850b0e1dacabb82750a1a0b9ca8795770c7218140578131052a1cd416181530fea04cc167c10d2ff5))))) (q (q (q (ReplayFast.packedGroup 6 0x3602069cdc101d5005e00483e90c0e07646e0800907d6002403280312ac60fa40df800f002e5c342a18149028e06e49ee83ff01a600d4ac0834d035616d406a88688373002430a86a70d5216320d5d3dd0496034a0c3d3170011035606a80c1015d019621c800900ca00c41c881b9030e262c0ea8ebb19a206aa0eac06500620e440c383e904c20e7401887ae8357415474981ab03463b2a0ded56b001106e600483e90c0e0764004956300ca00c41c88369030e262c0a981b90b6a086c37e81bd0246035405790b30ab6177438141bd8dfa064c9a6836f208d06e6032803107220da40c383e904c2496c5df84d683434e9c004418bab2600220c3c0092ac60fa43038da503b105bead48008827342ac8098561214d03ae00483e92ad5029610d81930ef61b8a04fc0a5013e4122068c70f0d55019600483e90c0e01940ec40c98a42094452040c1856e068205fd259001101ee01c8673088101960048065019e4962032d38100620e5c0df83ff07d20d5c1df80d2806300241f48261037e54b4a8483fb017a033c01885e500f65d7c49480030a120194a19836105e20d5203dc00908460fa492d826100624a840df827280cb002430381bf0c2a25b418e85ec80630e4c9504009806200242f987ad04dd013e1249038806300243d680310d3a0024a4d85c3009e253c00480310d3a1af433c866329361b0c2e1806500f6417c8d5917f0fce00e426885310dfe465a03dc0310d3a013c00485c325fa526c05f85f3059201ec28283df2a62549203dc06500f60e4c05080ea817f00242f98419052245cc8f3872523a5013e004804f017e0ddcb2d40bf809e00c434e800910a21af43db91730f521732027c04f072e002401887b10d3a170ca4d90a31ca61732027c0310d3a4c0c00487f90f6217cca77822b12821d84a15804f017e46248d69041235e170c35e949b0d261d042b3905f0cc646ac22f81f50daa0c5205fc0310d3a00243b086bf0cf206f2018c031017e36ac060950f297a19ec00486c3170a4cbc2598d4300121eb40ee80d1248d030600480bf0cf61e943db80c1265e5d7c49c40bf817e00243d981ff214502fe05f80c10192543c41040bf80121e9413d80c10f4a0f84004806500f6228c1da8d530516033405f40c98012019403d83e90192496c6e740c1818205bc09c417f82ee167c81b416f80121eb209cc0090be6428c87f872521c904de2e08edb219a11ec85e40c1801253b205fc009010736fca4d403180121eb404140259dda08ec886400980121e94032807b0e7e00942bd959d0be200c446588d324c6209c32e80bf138a03aa05fc0c10bea019403d811f01c637f409d82cd01460f6c37095ca806317c42ff806500f64aec0c381370539009632e96ef05e50026012950f00ca009403d80a101d600c409c857b053a002406087c7059a06e42f840098272002409c806500f60b041d2816b1c2205fc07b80be82730194012807b014203ac01883e32f2a0a7419982cc806300c4a878025804a062a018c03110420f841fc806500f609b4389959d1cba381c06481d5027e179c05785d3282e1bf43f9885508c604e47b990e121a612bc00390c48063009442886cd0f62009403286672e2215ec1f4807b01921d5c3898e0703aa0a1437e85ef02a616ac1b58f97246618841bf4025880a0f4417b87a50182019403d85f50cba0e0c018810307fe08a4012870d042e4b7416682d1080e211442188470da2201c41185892c921a84040822102de0962114c76705b100c607582c52c9603042fa865d01d61474421926707a20e0c16288450da215ac3d2806500f608a4018827d030d0b6617b963705e5061e16695910be104a644e800b089d030606083128243010409040999282345c28a406580ca006c20497110af5019600d809910aa1d9409480990176045430d87f30dfa14bc34b86b10e8e061c7d7806500ce0b64b3741298036026418181290dfa1fcc1c990b286070c0c3b283c301ca03ac07380bb013a0454185969b058e3b42185c2c71f390c0e313876485ef1fac06087e285b34e94b1a84a92735068675e8e470dad04a61c083750ea502ee05d80990dfa1fcc03c840c824b04940948f7f03423d6205dc07d01750ade03c86d7033e23d2155c47308b90a9630284c70c2e0b044da882d018d0a6e7b990e109ba431214bc67f26b5097e225839e84a3147c2908a4e8473126c24a8f0883e33c348c68497233107b647680a12b1a55da0f5c2770b91074622b89091789060e0578183149e0f7416c8a468307071c520807b0f56060c1fe821918f2283c3f0934d03a1060e05783dd13fe289c3308a468243011c09f411f87ea2232083c1991eb503fe0ba85b32f1d030612f80c12bda0022060c09d2f3e1d8a05fc7c5017d01762c781c719f61e3402e959d019635541e4813f02a612bc9cc86d3027e01e406080ff172e31ac1eb8b8281ff041c96680ff11e60f241e887ab19f62c62083c57b0f1a256c14e40ff827e021c96684bf09961d5418582ab2a72054c4688d550f9a2b8c4988aad161d00263f985b901a20022079cee714ce409a068c6550b2a2b12061c48d1db502fe063813e811b14eca39853080e7291c52080af0b5617e403d9547149e54b40a986070eaa1b643d088d110fe03fc2ab8a4b136a0c7a02ac05500e602343c68848811b) (ReplayFast.packedGroup 6 0x13c00c80250f5d013e0b5818b050a0e5c02740518036006409f805101e203a41e540f181d2006414e80251a420c7409e866f063e042c04b81931b9a037a074c01901d20a1418e83bf0e7a04f42568795012e0fcc06f40e980320e5c437405180320a7428588b30cdd013e25190ae803312cc2578019042e12a437e82bf010a021c14e8051244a485c7dd805b01e21c4c02780e881e348946cc811500661c6c39e86890d261a5414290fd22ba0e5c1038e290499014637e82bf04a60924078820d060605ac02880330e7a0a141cb91cf238617147da40518e26014210bc4af096612a414e81152342463c8c28fb309c21c4c10b804f854a096402740198266006408a917b2342463c7c086b30c41006637e82ff21e2094c11e8437006600643938b6122ad10de39b873d16c20a141cb915085ff045491791a92496481c7ca87270c41013e02786fd057f48bc8d4921b249617147de404f803610dc028831102d608b418181d70ab603c48788177009d014601984bb22f646848c7918505fe3ecc02897e4804b1bf400d829d1dbe348487d80330ab60afc437909b004a095487842bf827a04fc6cc8259054a010c0b59381045a43740bb8d6b207200c438f850920b5009676f813d027e5c9c1c980a11a2e0094b599148840b040c9c341ff857e07fc2258204857f07fc15f8f371e7e11fc7a542bf857e12642409216857f4894243920e83ff07fc22882bf1e7d11460ff848d21b907fe6cc850108a2141428181ab0872011c26b946303fd135e21c84c70486539c26b45059d1a393433c87d88a0743046d784510a0211ac28193f70f7e02bc98290050332415a281d30503ff07fc91244518a023cb47a5844b8cf2112c33c8451035514062808f2d0a063d1c24a8f3e8a07140c2bb85050f7e19bc05745058a0615b466b8d9907b5140e66b8d9909ae36ba280c49921b913ae2b683da89af06ac1ed8047280a19243228d2d0a8d034e32380af02d619bc86e8fd3203e067426b833721d212cc25780d30219121601d936701d64ec223ec69b062a131c4c693db07e50da690c84991e7104c61cb8eef0729015e148805706d20a52061c0c302623ce423e8f428263125c24292108187488c7a484812429015e09886c302620ee413e873507e602bc2d9827d0e6a015c86c80c32179015e1dc827d0e660fac1f9806b0d3652f44cb816f05760742024c04900ae124c24d90bc89d301e4488849912650586251816089cf010c186816c899719c405744c3801e130a24ed45901f21642188ce0f172a00f40c0c401030223aa064c4e70192127412c87351206132c0af86d300a6092c2d1846b0621139e48180c90e6a024423844cb8b761272064c90301921b0c0af40c99b7e03221bcc07106f1032624e82590da6092c064805309960c46188813c89af08bc28f833689a700cc1178ffa899703f41bc431180d6169404785a31889032604880c90d86240c188449d9206127409840578092439c02b90be87530ea413144c5a43a462c11e9154893b1cd46da4489856e09cc1dd84b5059a412c2c141d1851e0742241ced520f608d48314477854e5ad401284770b1511ee29d9473156111de123823104e226e477b4025804a091c1188efc83d70a3c0f544738fee115613b8a0e826f12dc09b43d38cf20f4a114c9e90d1a27aa0f6c1ed08aa11f41144455a36611dc8df41eda382472c23a91b4801307b4004443990ce002221bc5bd001108b6116800887df0fbc00442038406002202ec05d001110c63da800888571994004442388aa002220cc799001110363a580088813192c00444078d4600221ecc3d900110fee36780088217042c00441cb839600221fac4d300110fcea21800887d74dd400443e3a6a200221edc519001107e60fc800887af34fc00443d38c1a00221e1c98900110efe47980088777176c00443b991da00221d2c59d001107360e68008873b164c00443918cb200221c6c55300110e2e21b800884bb09740044219843200221bfc98500110dde663800886e75714004436f92aa00221b5c8c700110da6abf800886cb26d40044357aa8e00221aacd7100110ce6afb8008866721ec004431f8ca6002218ed52d00110c566ad8008862749f4004430baa120022181d56300110bde467800885e7475400442d991360022168d44900110b3631d800885934da400442c5a5be002215bc61500110a963178008853b16d400442918c2e0022145c61900110a163d5800884fb18e4004427b8c6e0022139c635001109be319800884b318c400442518c0e0022121c605001108a624491b08443406480e87272021085e44f80e910b248aa0ffc497246d07d632f853483bb4de400441d98012131c15281d5801218144da92cd0a020484aba41b9801204fc25984b111d106ae70b800882930024a96838b0fc10356004804311fa051c27389b50c0e0382069d09b21ba43c439390c10916034c87484b5033a152c3c3901f000a16042cf8c9a81a743040a9909b21ba43c4069866f10de3b7c1cf824325924212069c48b095243442e280ef1f4d019627f8482806316dc2f640178012181c1f481d90012005c06983e904c200c41ff881f07d500c6004956301a60fa47d8806504c24f7432283e924b65b142cc4017801200c41cb898b002e034c9c58065077e0ee4bf9835b06d2)) (q (ReplayFast.packedGroup 6 0xa440f6842b0436165c0c3825103ba1b5c3b49013215204e401e8aaf101a05dc0bc826b1ec600745c184dd10623122027c1ed0856013c2cb8de9170605dc809404f84fa1da436b8207000a42a484781ed022a07742d5804f1c021e2c64d9407143a12f2103c3b904fa1b5c0f69013040e42a484781150956429c02f869121621ccc10283e2840f081c96786c4809f1c4c0028e010f1612c439a94f5214a42bc027906083db077436b946f0dae015c0f6806b281e1da2135c6d701164292108c5410b75075e3af8016826b045c2b4845481f316ec02b40cb851e04d40eb407580ea0a74a6c80ca80eb1f6c03a40cb853a0a9203ac075008e16ec0658683088a03e447e813c81f3064c1d284d5019b037c4d692f280eb011c0e0828b027a025c03688fd01f232cc1f78075029e4f8c06f936f2a7d032e0c982eb1166114c06580e1021601d61d88328802304fc2dd88b300224fc40668210802316ec01a81931166128403a8ce90fae0fbc9c5801d029e10e406f828100220d1c224825904d50ca64398328854b16ec2bb839f054a53ca0cbc01b0682109c16a971902de05ac3fa8197259210fa1a0c13f00321f6c1cf8341051210fa1b3c4a9095e12cc14e858f0e26128c21d821b1b4a5c342c8842100363d8c85490a705e63f34809811b0ace0d9c0bb8b82887712bc2598713022a108221bc8571a961dda210cf63215a42a431090a486e328ac5208a0f084a1b1c4f543678a7e056c0ae842115a9041e1b38371020e3aa21e9c28f07a5100e52086e1141d10060868a4087e70a1439d43d388ae283a1e6c46305aa12dc02583d28783085c1e0434987e60dac1b7821721b60d2496d40f181e20f321d3c3a720cd0fce19c88d906dd0f2e9089219091647ca10bc2170902126486743a7874e3c24127918c8783432c1a490da877b12342458f4c86d33cbc24c920486473ba406d82f28643131c148840306dd05d61908c5302ea2e1a0dec153037908b6116821a82330efc08c4181880206042764313808e012c179430987fa064a17fd04d09b64142178c675050a36fc35e424d857e0934a1885bb0aee1df215fc08100350aa61488510854b13c415b813d049601b427a424d849a0a949d9803b09820aa42bb815e854b4c1c126d425073d00de1cb8036846b1c34bee42179dba11fc76b4215842e0da410a84811e99085e9159211090e3d0a10ac47f06d108368f9847f240903b607685a883d704f40ecc13b00d60ef2078c32308ea03c20ebc345178906ce36586fa834b13fc0f54145850a0ce208cc13307c503c62468ed681db03b423a848d1e0d03b6782848122e903a60ec85ba804f1c4c36140198032009425980270dfa0f1407487210e46464a074d1a50e4a48a2013c025095e12cc25480190036009c39e8259050a1bf41cb84a301d203b43aa8c3281db04548b791bb23a2477c8e286210b8a0c247c640e989460e5c37e811501d205743ac8fef237647440b584db08f60c0c0eb912481d31bf43ab81152376474433584db0a7651cc21d4027803630ec1c0858f053a009403c801b004e00cc37e84af010a0064074839301da325c12d830302d608bc26984db1fe503b605083f9048613fca5c83f30c5a1c1c0638333099217ac2f482f10cad03a608a91bb23a2013c26d9125192e52e41064027872e128c08c80e90bf6009a074c11900aa20944734027987604640ae802718da15540d9968b1bf1009e61d815d004e35241168825166d009e0768b86804b009400d8019053a04fc09e80e901e205ac021802704a208b418180cb00aa075c0a281a520be0f0411a8177206240d45b0871720750696392824720cd05160b580550dfa00cc1e08177207a091c81740f181d2009400d8019053a04540a280f1045e06947f1802f0429069600d82470dfa0694019971920e108567f084ad2e323f9c127905e828b04f40128019028a1c9439082e5040a42620a2c13d004a00642c3850d16c208141cf9719054d03a6012801b00320a740a2824d054a0c7409e813f042a3c242c380e9042d085609e872505ca081410a42a5872e128c76c87251e05051609e813f004a006c00c829d02d6010c01381bf04a208b418180cb00aa051437e8033078205dc7634145854a1c9438b8cbf1e2a051478842a59e12333438c8f43028a3d02126c0f1045e3ac210bc7230e4a3cf210aceb31e123c34390822e834b08bc37e84d300661ef47f9416d827a05ac0b6814b1a5609441818214828b0a94284803081e30454116831d0606355445d8144804b00943cb813d01e212b439e8737050a2d841cb96bc81e31e5c3898019022a03c401781a50626128c85241a5827a04fc1cb82850e721cf45b09727090503c609e813f011a0a1439c873d01d32d84b9382a6811b0e5c25190a880bb3f3c0d290a880a3120c766804f89b611ea01bc4a31da50096768802502d6062c14287130032045401b84ad072e128c8b1802f00a100de012816b027a04fc0c582a500860a74116805d04a206fc39b850d0a124fc4018905f049e3852012c7130032045401b8eb31fc600bc7f084a1095a3f9c127905f004a4fc201bc71300320454027873d095a00dc848802f212901461cb84a322c900de08a8f091e0a136c33580370119013e768801b050a06941cb908e804b55bc466401980a205ac12881a100a2) (q (ReplayFast.packedGroup 6 0x7c05389070086132a08cc0570232009c12c824b0b7603a40af81eb0ada241ca0c411988e203a6074829481f30adc07c40e981d2015a061d0db217e13747b6405ba9e20a5c147402784fa439401384a90232009c25784b321f23ddc86481272145009e00a81d5004e10cc8728475039e0f2a013d0e5002a075401381290419009e094801503aa4394061818d022a47cc7dc805b004e14dc43a932701f215742bc84610d264822061c015298e43940ea84d11bc645fc89481d9048a030a0ecc01509a2378ca63912922fe4f1c118915283ab15dc07c418d866a16ec1df81d50319073e219827d09660b5a061d1c908ea46f200ac0c300ae076c00a850d039e1cec48b8738839f073c13a4015802a07640edc2d7039f0054061812981f20adc199946e8187024400ac01502521ab410a8ee50d5a092c249849923fa39e406184eb0b7504a60118f4d02524c141808f2e8253008c7a6801519c63d0c1258129074619e40ed412982520052011d0e50046073c24690c8839f120400a824b0cf24c140e78e6103b70dbc1ed86c3042213ea0e7d3050253090c2b8827a804712341b48023018702bc3df84e8804700542dd8e97042a092c2754015818600540948023039e48ac24b8f4c839f126c24a8f428047030c00a812900463d22094c129056e09bc121930482530c5409440598d2a016415541278e4e049c310403b801e00ec1fa419baf2238c2063c2c507b60b040e180c68313220c27241558082012c45987f48273325c09c8c3a819716ec09b4077ac7605bc571401da7465a6434e81db0132073c0c4807728160ffc00e8259094e4c049d68cd904960d6c1bc8db8803b076cb4c93a301320624a0583ff03e2073c39a801d02de032c14792dd020610640cd40cba7464f6cb4c801d015e0e2405785bf0196118c06e80df008610a40aa41f1821257c20c4c1db05224dcc13993a32d32076c28a972301324dcc8ad830f039e0a1439a801d015e07c401b888b01ba11ca01bc4a3006e01f40c441f1821e0444084830f015e03943af84a303e20c4c0fe80cb0716139c48d41f1a6f60c8c9e280ca83b75a649d1873316c21c344a08328839f5a649d1869d0e7219d40fc94d104f90606145818082a3073c0a841d38faa1fb20e7c99f2f7d06166358151adde2c6207ec22f0035035e3d78298818b0d1c1848394811f172c791406f87fe04c2028c29100a201bc9ed8243011e128413940b5a3160c648ca408f84960144037801d098e0a441218273011e16eca74894d29cd025e11c81f0811f01ac04b406f80a20a44121881900de01ac01d808f095209ca037c06f003a0a2421f406f848610e402882910d3619d4a68827280a30dbc037843929560142037c33906de07740378733123901be0ee836b00de0074217406f848603bc208943680a30dac121881901de0e7a00ec05100ee0074014c1c3014e031c0ed401d84860a44139805100ee007404b86a9018a01bc4a084c70486128406994e70561007602886a9016a502c19f894107fe0a4412184390da6014c139801d1aee09ec014828505421054641827e8053090c148827b00a21aa421c802903f61eba014c2430522014405a86a9018a09cc21c86d300a600746bb83db072e2504a0582af00de131ca7388a509520e9c2688545262a14946418713039e12440148877259614c48488ed504aa42fa00ec4390de219f437586490da6014c121881900a21aa405a80c5128201dca05806f01fa007400787e501a60f6c0a5815101ae02843d7822482a30c74327839681fb10e436980530486206402886a9018a01bc03b84c7018e3ebc069887d07b5034e2ac868f20be09546b740c588fa534ca6b8675087102d602880b527b602d402886a9087219d4a6881dc816b01bc9d1824300a201dc04b881900761c540ee4097894a0104047406f80a202d4144405186d62d841b740339a6600cc02892a526990146019816b027a0a9c21786c300a200943fd82050e4a0b92028c083293655bc435402f812600bc1d583b3083900be0d08251057609f404b802f07be0f8465e89ad01be003c0238051055a0642028cfd90342094413e80af030a0cdc370866f01a6059c205402f80de068412882bb04fa025c06280dd01be0b6c0238045083a00bc0b3840b0c8d00be1fc93ab015e19bc08a83932faa5f1407e87130e7a0e3c1538483005e014207ed2fd085d031603781a104a20aecaab910701fa074c062841d076a05443ed94f10519054620e83f9076a06842e9827d07260974286840b058e054418b8d53010610fa163c577032509760d085d304fa4dcc1cf857f040a0a34a70867b1d0e05449fa825c855b0f0c2bb80f080df068412882bb012e01bc156973b01ba037c16580470b3208aa156c3f9279a0ab20b3c57f060905660578c2d06fa0b1c08a807d165605640b380af06c62cac616807d07aa1eec64742c7822a02ec185809d019e005c5be8bfd058e039c76896351f390d06a8a828e834f40fc4c18ec8820f1dc40d38127020d0ca61df83e285d70d5c06e837f220d09a67ed8fdf20123fd47f982691ff504960928db0847308e4785849923150a2621c828905890ac6452836b05620dba152c6c308e109ae5098b88840f0f841d4841683db03743fb41b19666328cb8e8c8e82f306c41d08802827318041d6404f809e) (ReplayFast.packedGroup 6 0x12e2014c00900a200fc14886df024253c49b784530cf2083c33f8737005209cc2578019027a04fc1f780f70a12007c06f8e63284254fa014c0090242014401f8453107a19e42ea82590052118c21583d91d3a1222014c0090242014422986490c8a1ddc41e82590cf24dbc2954009801200fc14e8463071a10ac20483bb077200a49ef83d90206021c74e93bc805f3b9485190c90f7a43fa004c03f0dbe0024013827d03420efc09e810300a2013409f802f007e00e406b9387094e0aa201cc94111924dca004c7af00a200fc36f804d0012064c0c8814d07f202840e180390c8e36fc143822b29364c9201cc03f0522013400481932a1e1bf436f819103860fe40a688b300f60144057801904e6175c029813f0072044c06692c9082a0f1c140803280b725049a782a880a701340c980a12a1e00fc00c83b900a60a4413985d70dbe06440e183f9029a014402d94f1280201941f094e480b713e40e4932480a700fc25593870551002603d8051007e0a4403a805300b605ac00c83bb0772020c1c9800928fa1f1405c83d9280212ac4a09324810705ac3b480ae80b701eca87808306b21dec028805b011a02141498143014602cc14781f680b70144057804d04ce36cc042829305fa031405180b300b62f3a041c77b00f60144057804d29e2020c05b8005018b014402680af04ce0d0c04240b780a253c43bd808d010a028c0868142811b43f481f872520a1020e3bd8c9702ea0d4417f90fc80a700fc03a805105221b4c3238a1d1b7e54440418053056602e4a77877704ae1f140538133011a0bb499282870d02104c379942f09521542046c3e104c6081cb96839310560d8203ac07b00a204f409f8075011a1f6c0b382f1025d023609f80a300a20234a87877b010a0012046c051007e05ac00c836c810b0a4c057854f0db25fda03ac07b00ea1bf4a87835880f7014401f86df0522094418183d70836191c00c407586b2543c0b580fd06bd0136690804c80bb009c01f84a1094e17da026c04d0baa4b5c145803f022a142c6f4979f0202348c2188513004e12ac25292e90622031402e84a90f5e42a47e687130a7221dc96597db215a2134852404d807e0b241b2850b1bd25e7c0808d23095212cc062805d08b100e601c802911663c0401f402981f20b5409b8679005204841664029805201341b2803e809b00fc01c88b31e0100a609e82d5026e19e401f85a10b9e15f4036802907b500e609b803f073a048478040259166064416680fa802303a403a803f004a05cc00884b50072068c027819d1f9e425486d87930cd900e603a90d8802301d486c90cb004a017c0b980e900ea004401f81a30ac2013c0ce8ed91f9e116c04684b129c2216c85d9067259601ec3398039088241fc2a487f921c10096042901900ea072406a84c501aa01d401f80111e76021c04680b7093a051c7fb90cb03924554030869508ba216c965918b004a12c4062804d0266583c8fa841f021636ac45b92211212110a026d18b02760134b0740d580ea0b6486580d500ea00fc0088ed9010e023407080050abe02dc0e4907f212a00940998f93046212c40dc9067018a42ec0858dab116e152c0868c8881c302dc1a7877a816f0eec01f836527be02dc5c2848881ab004406a813d027e23f475b40d5807e03840a380d5276a1f12070c08d00ea07247f18fdd046208f48338ff90cf6107c9ff8ffb0f063ff2042d019215201d486c807501d200440d48ed91f9e00fc043808505a20382042c03f010e02149c582b707ae0382085d5031bce04da03dd0cb007e12c4074807b0b562ba4118917680f7042c86580e90b56018401f869508be216c96584b1023201ec8fd411980c200fc34a845f10b64b2c25893ff0cc608c48bb80390881042e2cf80e881f30eec9ef408d807e021403a837301d202341f7909521b203e48548395021640640ce8fcf062e0c6c83390e10f0600141a6823120fd042e85490d9069e0724002907f0f06438420f960e81f300fc04381a903463f3c0709018811b0dcc04640e980ea0774057407580223b6401f84b300ea425412990da80eb00fc85484b30426436c7c990672876107c999405d847e22e40c9404d82be5c9a012c03f038a070c3e28cca802300fc03c805d003603e4026813d027e03a4085839f00221f6c0e081e9004a01d45fa8de6821701e409e806d027e4f1c0858045296a5c9c3ee8bf50826533a085c079054d03a60749018809b03a480c805d00f20b5409b8079039219e4153804d00a2114a07cc05d01d203e40948079027e04f480c81e90216060402282a68217225c1ca40f981f2017407481270252042c08c8395072e01e41a39159054e08ec705815f97ea5242085c07920320c7c09e810b005d04a6074805d01f24f1c812412780f204fa08cd035047640ca07cd19704aa48aa008c03f0fb6009414e80750d0e004202ec01b01d2406403c813d027e23f402e40e981d2006c0cf90a881d3425403c824720ce53fc123906700f2006c0cc8fcf062e05b2063cd4b0e6d029e09e803f125a0bda038d3ad0029015e2b783bd06d100fe08c86c300ae01c4013803f02665a9201fc1190d8601c4013873501d22e4401f81a480e303a407880578496015c08c86c30b7603a407c869b03d615b4a6880710a1a19d406380f70a0e1ce412c8e7f02ae)))) (q (q (ReplayFast.packedGroup 6 0x5f74bbd8169003d016e0008395047e1dec0c9808f00fa027a026c02d009a014c40d842e809b000402c829d0436163c02d8053015e00e41488099094e14549c997dd00da01749b383e900be01840bb900f0099018600089fe80bf0004057805900b6163c14e821b094e014c01c805d0a2a5f749b383e905224e4c0368099005a01f402f8ed080bb01642539373095a00b402e405f93ee05dc026405d800206843fb87350801016e02c828507e60dcc25381f880b3000402d805900a600e4148827d0d82032433d828f077213ba02dc0590132014c01c802d0b761b0433d86ed00b64eb4487857500ba354c098801c80bb000401c828507c25aa4364405b80a601649ec802d01e1016601c802d00b211c412683f3015e1efc2a6891280b300b4213844d00025f7417b4053805a1914384805900a6097c23585bb0709016600087090c8a00b460381ad2fba114a029c00105221a6434d85110a2a4e4c2f197dd0662113c0654039800200b401c8709009e28140298857067a1cdc28a86b72fba113c0764053800200e40278a050e12194401682910486509c0a0869b08ca16ec04b404f8e12194414283f30e721adc42b8623064100e601c8145000200e402780af06ae014c50782bd0849014e000835701ba00b43fb404f805a00e4000835701ba1fdc1044039800200b4148803900a2013c06487350e62014c213867f0366114cbee851680a700040578a05005a096402c829d0436014c3b683710d6a425452081bb0451014e0008291074a0f9ca2a84d8809f00040168a05007201440578291009e09640298e7d01ba08ac02c875f099e13bc399842e80b30e5c017405380021fdc52090952136137c7b0404f800202bc502802d00a60174027876d0806426a027c001015e532c02d816502c6016410d8f010fae171c02783170b3e0004785812507a5013e027916680bb00041cb86fd172e45bc091934c80b7532c0b2820100b307341204053800200fe0b780dc80730ce40008a05005a02bc0c580dd0eda1ad47b08a41141e02cc11440218522352c33a802129a250ba017c0010dfa2e5c8b78f0300fa4d32016c0012d36024401680290072086c01784a90a2a4d3c38483e3099e0a449cd80af00f200fcba093a500a605dc4fb80590002024425997e280b30004048969b052200bc254939b007212cc28a83e3099e4d3c01f9741072e0e9418b932480a700041f4858f009a27dc808404d8002086c057832f0c260134000821b0c26079440a8801035e06d40a984a3047e55e4a08835c809b02bc1b18892807f0004b4d8091005e12a4148939b095e000428a943d03421cc40869403148100e6000969b012200bc2548291287a0a1413d402f800200bc04884671f5e5a6ca018001012200bc04584671f5e0b1413e969b05ee00045208731021900be000969b05b100b6000970d0122019c2c8808908c6101c14e899080530a74b37402784a2223a00fc7d706d9006600085e90bd6178c9f1830d008e2382008c047012900260008090800f184c0bb859f02b617f42f08399031257e43c28264800300040148009000e009c13e90e5027a17dc017805d0e5e4dca003c0070522002400085d52b1a094402880af009a0a1412c8077030a02bc00c83cf070e39440084019865e003a008c1511939003e57e85331665001e0148009007e0f0c1c6873304050006004829104e600fc00084a7061e013402880af06ca09ec14284b3027e028c36f873500320fbc0c28e35000e003c00f86b90d6e1ccc92880210d5a163c1c180110e9e0bd43b583d10569004605797fb1c6a0e0c6eb83830f3622f493185b0801f002401f829104e6000425386df061e37cc13d8735096604fc01480510986011423b4001852209cc0038009007e0d940148051015e1b7c000800f010e10a42b9813f0072016c06380450086151c2ef80d30bd9001e148803f01ee133cb03813c80030024148827b04e600fc029805b09520c3c00380a70e624d3c0048713007e0454008853910ea4c9c01480011f4a43c485f9083219e136c02c4001805a00047ce877f21250006000823d20f900062e2800109b63e9a016d0b9212217147d0400780121c4c01f8115052209cc029805b0952004429c887725960c3c01480510a1204cc39b802d00ea5f149dd94ef04da017c0039091047a41ea003c11500121c4c0148011007e14e443b92cb00be001c7b0823d1ebd017e85f80071ed900b600480530a121cdc148805b026600fc13984a9061e17a436f801f03860d94028806500121cdc01f811500220c3c01486df04da01ec85c9091217e430c348824900c2017c831907b202a32e4141802d044d01ee0048713007e0454008853910ee4b2c36f804d000e3d847b88f6d1ece1a44bf2805f1ea64e2c7ab4007800e2dd4867407580121c4c01f8115052209cc2548011005201d413690c521a6001c7b9407580120a44139803f09520c3c0288065ab5e215ca77932480b700a401f813d0a0e12e2029c03f0dbe007c004829104e6014402980a705521cdc2548465027e016c06f841b032d016e0e182330dda1b9c0fa405385220024ac6803f0dbe007c13d827306ca00a4028873100320fbc659803900b6014c06f82ce80a71cc40e182850522398c1f285ed0a1e053c2a294572c3613ec1058d53026100e601f813d0a1a) (q (ReplayFast.packedGroup 6 0x761cb80368033000402d821a802700040058261015e5c34a0480892d2a12141fa83970045003600080af001e163c005870d052200741f9801901c6044400980dd004a0d8c006807901225c3400f829d0b22144410d84bf03361ad407a8b832f7233bc7b38f5702562df42fc853f0aca074a006c0010016003c386801d07e600941ca83970032044400980af001a086c217800101ba02bc1a587f7141e290435a89ef02ee02cc7ab400d853a11c4126824b078200343df8478804b000400e801301ba02bc01287132746379c3fb838908410096000800f015e002c386801d07e60064088801301ba008c087978728120c9c9dd87368047000401b83670121004e000800b0032043c084801d004a008c00982f3281254349d140238002009412881bf0016006408481110e1a00741f980af001e03bc9bd977728be0e7c0118001061a02c40158b26804b09440058019021e0424386801d07e61d7c1cb401980161c3400782912882145400f801904f5007e00084a901210066000800b001e4b5c3868515121e0a4428b84cf003a0fcc057801f28be037406d8019074a008e0b080251225007e005800f0e1a145400e8001022e2904201801f053a1284061810d277610dc3a8829a803f03240ff401d8002003c005870d00420074a208515094e1a6c360867b0cea56d41ff82b90a46037409a401d801e002c3868109021e007c00e8023005a017c0fc402d80020b4c01080af04b21fdc017875f01b9008e000801d003e002c0878109001e00843868395072e008c12c875f03d9008e148827b03f2129c0068aec803b0004007800b003e043c08480210d5a1c345078a41003a0e5c01681f91dca129c9d68022805b000400582590e6a1d7c06e8277125e043200ec001015e003c1c48a41004235fc016825900721cd400e403984964c140ab8562803b003c1c48021095a0d14a48801c805b003c010800b0e1a07e4253848e804b0a74459402180020caa00fc28500161c3439c800f009e0082007c00b25ae000413e8285001e002c386801f04c200946b6978701123ebcb4a828f072e1cd411986c50e861e22012c01f005a09f40128039087a032201cc0250016007c386943f07d6000413e8285001600b43e4870d1df202bc216800f27b6118c36085bf11860e5a016c00b0e1a0a4483786ef0071009600f827d00161c3414880250e6a00b401cc43927b6509a016c00104fa007c0128735043602bc2cf802d04fa007c142800b01ca0e540c980c0805b000413e82850016007c3e48e63015e10b4130870d05ee42acb108396804b002c386906f0e6e109c057818702aa34da00fc1dd004a007c057802d000216cc2cf974d043500b6012801f084e379c76d90e7049e41a200fc00b0e1a007c07182f6803f00040488025003e12940358faf058a02bc13e828508c6086c2cf970d0b2201e4005943f086e00b4bdc8389033500b62cf86f5016a45e40bf84dd16f9007e000800b0e1a007a012c00b0e1a0fac000802509560242012c00104fa1cd49ed8439015e0a1400780250d8216cc0ff82410cf60b4c5078a4104e2419c26d9126804b000413e873527b610e405784630436167c01f8001015e24240e88a41296a0cb44598106801f09f4005870d001e1a6c1f5400f8002002c386800f0d4a007e16a851502f60242007c001050a003c005870d0522007c068851104464ff41ca823f0149007e0008285001e1914328829100161c34354846508d611bc048824b084e0bdc28380252fa215440378394801f4b5c005c00b0516003c10c828501260ff40f7809b04fa225c63c95ed0b7607cc2599401046d003e0058055003e003c58c401f803601fc007c00f003e002c31e801b070e103c1e78843100e13cc69c8051191d003e0058055053e003a00fc01f0002002c02a9089005a18fcb1b89ea805b000400d9089071223dc523401f800228c2005c0510072014c00f8059050a0f84026800b0cee015c016849f00020d5c1758045081900b6000800b009a00b401c805300b20d5c142801f0cee015c03085bb095a086c05794d5051e0bac55780d90bb208acbaa89ff02ee019468d81490dfa4d34134406580021dec1d781a680c30a74308837a80af0a14a68867b129d002e01c8059050a00b4005861100ad002e000803900b20a1439e86ed00a608cc026801f06ae00b414e821b00ca0e7c3ed8453001608d4459822b022e0182032c04d053a0164142803907c20194bb2819280cb000400f850d1282013414e821b00a600e402c82850e7a08cc1ab802d2eaa018600087c907c202bc4ff817701e60a0c2f2805d830627ba02cc039005a02bc026805900c200dc1f2801f00a6017201bc001006d018602c804d003e014c01c802d072e0f9402ec05d045610bc00082910e6619dc13d96a9287a017e253807080bb0004005890f01b21fdc4578a4108a60e7c33b810c80b30004026858f003e02bc01c802d052206fc12880bf1dd2062c06780bd02a61ccc3988e6300b20d8c1cb875f02c6243c1cf83c108a60a74324821b0a8e17b42718509023a018202cc01f03161cc43998039017e02f41288ee907d20134057802d00b21d7c487839f29e230841464059800200b437e8b971e1e047477a404d803e00b413e873305aa2504217401f800200b402c804d071a061c1f582f704a2) (ReplayFast.packedGroup 6 0x3c00480db01de040a007c0031172027415d83fd103a5e0400480c901b602f402080110116003c45880e51edd003e00188b900125e0406480db07fa207405e8041020a3a0c96b800e8023000cbc080071c760414741800f840600dc1c6400780060274038800f016e026436c8b03078a029c45a96248007015c001800700220e1c00a8b2500ea39549398bc2802b342c46b884b01ad0046001800700de2c4c58886d90eaa589446987cf01e9001e12880448007000c03f83871786210c1bb807f00060e1c5e18843100e030c0308d39191d000e04b809301423532000c01500020944003801b003200440d0800329520172001c6f904a2131c27e81770b3e15740df81df02a6000c6af83db006214f40a580252b4e146c2119021000a119c3fe87850e02405a001d38b0006119c1b54011803215740ef8017002203ac02c4011802205dc18e83a50dfa1c0c8104017803205dc2cf855d04a2077c0a98017003a009c03c803d035e1ff49318e3101c6061c80c84a901360f8c7ab84cf010d009e0ef80190aba005c00e81770022406475e80990176319200ec8b300aa051c0134017803200440bb855d03be00740c988b32716383c233806d07c614542f484cd002e023406984530869007612881872032026463280bb1d7a0084110401984a20d941164001802a00040288b330eaa2cac04c86d921c202cc86e4007802a008c00340158036000403380010032094400a8365045a025c00e9612802b0204014803b00ba0052014c05d1dc90066185831d0086054c128805b017606fc01483f92a1e397403883630eae00640db802b0ffe0d94456926704960f6cbb9805e8053094405d805306ca0024011874c80230e1c03083ec800f18a407390da800300040e38007005200442dd81dd005100460ee824b098e090c312802f009e0d2423694e7006632c46c58011015900be12180e9286e10441624029838e024407680f71ed1001e0008007005206ac16280c506de12840ee4029800e071c3c786d301e60772003c00701be0382003c05f01622f12000c051000201ccbfc80af038e031c05b88051012498c4008007005e032c01488f1002601c2014c0af038e077c0428101023e38ec07180d1005100be0bb80a8800f498c057802f0196001c05a8076805f498c14e846301b2038c04a83f703c205cc017407380a202ac0398c6501320174872407380a202ac1ee805f018e203c46b8072800301441618051000202ba039d53900f50006055800100e6000405596ef016e317a039c081049603dc02f80b9018e027c40588090fe2200404780ff01aa028c04182af00e502e607880fc800302bc1f081c701724bac07c800101f503e604080f71db102e6004804e8157101402e83f1038e03e468a80aa80670dac0ee804f017213dc01984d68207111c162410180e208740424033857e32c2005c00b0065003e0ac800e81fb002c09c40fb80160d0207cc00b0362003a05dc0bb001d00c61488030800300047cc40f78016148400740a98152003a07ac65b001d03ce00083fa81e3002c18340ed80020bea074c0010b35039e296800e81cb000413c40e191c6003a06fc00b04b501a6000806881bb002c6df40db800258d206cc00b1f8d035e10f800e81ab0edc00740d380164e22068c001031d033e0009752819b00046d240cb8002086a064c0011bed031eb60800e818b002c95c40c3ac9a003a060c7f7001d02fe000970c817b0004bc340b9822e003a05bd71d001d02d6b15800e8167002c50e40b19c96003a056cccf001d029e396800e814b00049b3408980020222051c0e7001d028616e800e813f02b4007409b8236003a04cc527001d025e0058c74812b002c60840938016328a048c00101b9023e096800e811b002c388408b8016191a03ec07d001d021e00080da810b002c62d40838016310203dc00b18d101de0058c0280eb002c598402b801600aa039c00b17d501c60058c3a80df002c58b406780162cfa032c00b15c1018e170800e80c30b8c007405f8016325a02ec00b0f5d005e0df801680b30154179403b800200ec990400f80020164007805f00e6543c02e405f8002002c0078a41149e1b6452387552c4a23443e680af0b56270c510405980020164518405b8b1e061a02cc00b0002003c5208a4f015e016c02c4017855e005a02dc00100160b7a02cc99d1ca9003e007840500af0a4400582430f5e09ea007c001001e28c402c81cb2a1e0004523801b14420e0402b40598002292c00d8a47009a27bc18e925b02a60c94507400f8002006c5138375001e072c52380578016000400d85b3149e18a43aa85fb123e05f44f786db24b6283a02ac0010735014e0058358809f002c152404d87ba1bda022c00b072100fe0058b8480730a74234403780164e1a017c29d085500b614e93a8805708b459b40258e8a53aa011c00b0d85007e2ad8ee0803b17741e481bc80330e0446e859f02ee0e640bc4013ae222ccc3ae815d05f2078a007c00106750036000970d0b21002e028800b0e1a0034007852925b9003e000800b001a09841bf80af001e042408780130042006400f87352c42007200fc00b001e1c34148840b04f50066005825103ad004e000800b021e042400687c906fe4b84057800f0e1a1ceca1f825901921bb414e801303ae002c00c806307ca))) (q (ReplayFast.packedGroup 4 0x34007950f0029003e001816b0176000400680090dfa007a006c003013a05ac0019781028e22e4036800f001a0024008c29d079900360019781028e22e4036809d001200343c0801100460e7c2bb80488023000c007d50f03290036001809d02d5002605f8003001a00240078017003200446c380152d5a0d52008c001001e000c0068b83002e0c74008855b003a008401440198002003c5c18003001a005c18e80110032009c01080250ab600a635980632349009600b8019001e00340128002804f0034001800f003a00966c38014803b0004001831d001e2e0c2d5800d003900660008003002e0c740078b830b560034004829d003200762ad82e72001006605f800f0006005c0068d872d5a0f7c004801900820a8c17780390ef1006601f800f017e5ab4004829d002e022403581710d3e0774000800f170616ac001831d002203740f34017801e000c00480cd019200f406d80691a3610c400a400d801a002400b8dc90e865f441014017800600343bd87430dfa005cbf88d1a802f000c00686fd07be1dec3a1800f06a6383c1a7961a801b003c00b800d0006003c00b80150b5a1bf200bc01700120a74385800f00121e7c016401780060fe492f86fc802b36cc000826a8023000400796ef00c9003e0078003013a004a007c0031172) (q (ReplayFast.packedGroup 3 0x3418e8001000e00243fa81dd01a20302003c1dd00060ff440e88b9001200343fa8001063a030406780a5008e0654213838b00450006007800107120042000c0070006000400786fd2f02003418e80090696002c00493a10181001e0078003000257b41fc881d2f020704006831d07c2105c1a582e9002600d4b8c83c705020b1400340138dfa000c006831d0012002a008c6fd078a42ca003c013000d003ea8780028003000ca8780011706003c006800900fa3ac2007c0010006003418e82e6801b00340408009001e092c0278ed919624f1402595750f7e135c10b400f801a02042d980091db5003600480110006) (ReplayFast.packedGroup 1 0xd8003000e002414e80cb0002003418e877b000a0a4c3b7804d18a10026011862b0102002476e40078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36451 : (runProg 6 (evenMask 217) (s36451,get4 s36451 0) p36451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h60 h62 h63 h64 h76 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z7275,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4799,Z7749,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5567 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),(R Z6452 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3712,(R (R Z7416 u16 16) u80 80),(R u20 Z161 20)⟩,⟨Z1127,(R Z4967 u76 76),Z1127,Z1127⟩,⟨Z1825,(R (R Z5778 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6636,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4087 u76 76),(R (R Z7484 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1323,Z5118,Z1323,Z1323⟩,⟨(R Z1974 u104 104),Z6062,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6817 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z550,(R (R Z4549 u63 63) u127 127),(R (R Z7652 u88 88) u104 104),Z550⟩,⟨(R u60 Z1429 60),(R Z5294 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2235,(R (R Z6308 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R Z6977 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R (R Z7304 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z979,(R (R Z4837 u63 63) u127 127),(R Z7800 u104 104),Z979⟩,⟨(R (R Z1658 u80 80) u88 88),Z5608,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2435,(R Z6488 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z244,Z3765,(R (R (R Z7432 u16 16) u80 80) u88 88),Z244⟩,⟨Z1169,(R (R (R Z5001 u63 63) u76 76) u127 127),Z1169,Z1169⟩,⟨Z1846,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R Z6708 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z4156,Z7513,Z363⟩,⟨Z1354,Z5153,Z1354,Z1354⟩,⟨Z2043,(R Z6098 u64 64),Z2043,Z2043⟩,⟨Z2852,Z6834,Z2852,Z2852⟩⟩,⟨⟨Z574,(R Z4596 u106 106),(R Z7673 u88 88),Z574⟩,⟨(R u29 Z1473 29),(R Z5436 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,(R (R Z6338 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R (R Z7342 u64 64) u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),(R (R Z4875 u63 63) u127 127),Z7823,(R u20 Z998 20)⟩,⟨Z1736,Z5659,Z1736,Z1736⟩,⟨(R u49 Z2498 49),(R Z6540 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z283,Z3860,(R (R Z7448 u16 16) u80 80),Z283⟩,⟨Z1204,(R (R Z5038 u76 76) u106 106),Z1204,Z1204⟩,⟨(R u45 Z1879 45),Z5986,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6768,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R Z7565 u64 64),(R u1 Z408 1)⟩,⟨Z1389,Z5208,Z1389,Z1389⟩,⟨(R u109 Z2121 109),Z6180,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z6859 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4708 u63 63) u127 127),Z7698,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),Z5476,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z6376,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R Z7176 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R (R Z7400 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4920 u63 63) u76 76) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5719,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),(R Z6598 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z299,Z3983,(R (R (R Z7465 u16 16) u80 80) u104 104),Z299⟩,⟨(R u20 Z1220 20),Z5069,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨(R u62 Z2754 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z483,(R (R Z4417 u63 63) u127 127),(R Z7631 u64 64),Z483⟩,⟨Z1412,Z5248,Z1412,Z1412⟩,⟨Z2198,Z6238,Z2198,Z2198⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z745 u16 16),Z4751,Z7721,(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z5528,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z6416,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,(R Z7228 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z7284,(R u1 Z18 1)⟩,⟨Z926,(R Z4806 u106 106),(R Z7768 u64 64),Z926⟩,⟨(R Z1628 u64 64),Z5573,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2364 109),(R Z6460 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3719,(R (R Z7420 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1140,(R Z4973 u76 76),Z1140,Z1140⟩,⟨Z1829,(R Z5796 u106 106),Z1829,Z1829⟩,⟨Z2575,(R Z6650 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),(R Z4100 u76 76),Z7490,(R u103 Z342 103)⟩,⟨Z1333,(R (R Z5126 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u103 Z2019 103),(R Z6072 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),(R (R Z6821 u88 88) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z556,Z4553,(R (R Z7659 u64 64) u88 88),Z556⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5302 u63 63) u127 127),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2239,(R (R Z6316 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u60 Z3061 60),(R Z6984 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R Z7308 u88 88),Z35⟩,⟨(R Z984 u84 84),Z4850,(R Z7805 u104 104),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5620,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6496,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z256,Z3811,(R (R (R Z7436 u16 16) u80 80) u104 104),Z256⟩,⟨Z1187,(R Z5007 u76 76),Z1187,Z1187⟩,⟨Z1853,(R (R Z5865 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6724,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z372,Z4176,(R Z7530 u64 64),Z372⟩,⟨Z1358,Z5161,Z1358,Z1358⟩,⟨Z2047,(R Z6124 u88 88),Z2047,Z2047⟩,⟨(R Z2864 u64 64),Z6841,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z581,(R (R Z4620 u63 63) u127 127),(R Z7679 u88 88),Z581⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2257,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2257,Z2257⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7078 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,Z7351,(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),Z4890,Z7833,(R u20 Z1002 20)⟩,⟨Z1754,(R Z5673 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z3868,(R (R (R Z7452 u16 16) u64 64) u80 80),Z287⟩,⟨(R u20 Z1208 20),(R (R (R Z5046 u63 63) u76 76) u127 127),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z1905 109),Z5996,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6777,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R Z7573 u88 88),(R u65 Z440 65)⟩,⟨Z1393,Z5218,Z1393,Z1393⟩,⟨Z2150,(R Z6188 u88 88),Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R Z6868 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4734 u76 76),(R Z7704 u64 64),(R Z692 u16 16)⟩,⟨Z1500,(R Z5490 u106 106),Z1500,Z1500⟩,⟨(R u45 Z2303 45),Z6384,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3328,(R (R Z7188 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R (R Z7404 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z4930 u76 76) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,(R Z5734 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R Z6608 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z314,(R Z4023 u106 106),(R (R Z7469 u16 16) u80 80),Z314⟩,⟨Z1278,Z5093,Z1278,Z1278⟩,⟨Z1948,Z6034,Z1948,Z1948⟩,⟨Z2770,Z6795,Z2770,Z2770⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4444 u106 106),(R Z7637 u88 88),(R (R Z507 u76 76) u106 106)⟩,⟨(R u60 Z1417 60),(R (R Z5257 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,Z6270,Z2211,Z2211⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z767,Z4757,Z7730,Z767⟩,⟨(R u93 Z1534 93),Z5537,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z6424,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R Z7233 u88 88),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R Z932 u84 84),Z4814,(R (R Z7775 u64 64) u104 104),(R Z932 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5583 u63 63) u127 127),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),(R Z6468 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3756,(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1145 u88 88),(R Z4979 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1833,(R (R Z5806 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6660,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4119 u63 63) u76 76) u127 127),Z7499,(R u103 Z346 103)⟩,⟨Z1344,Z5139,Z1344,Z1344⟩,⟨(R (R u103 Z2024 103) u104 104),Z6080,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2835 u127 127),(R Z6825 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4562 u106 106),(R (R Z7663 u88 88) u104 104),(R Z560 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5420,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2243,(R (R Z6324 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u60 Z3068 60),(R Z7009 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R Z7320 u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z990 20),(R (R Z4858 u63 63) u127 127),(R (R Z7811 u64 64) u104 104),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5633 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,Z6510,Z2473,Z2473⟩⟩,⟨⟨Z265,Z3821,(R (R Z7440 u16 16) u80 80),Z265⟩,⟨Z1193,(R Z5016 u76 76),Z1193,Z1193⟩,⟨Z1860,(R (R Z5970 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u60 Z2645 60),(R (R Z6749 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4194,Z7537,(R Z378 u16 16)⟩,⟨Z1375,(R Z5174 u106 106),Z1375,Z1375⟩,⟨(R Z2051 u39 39),Z6146,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2868,(R Z6848 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z588 u16 16),(R Z4660 u106 106),Z7688,(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),Z5459,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2261 60),(R Z6354 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7112 u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,(R Z7375 u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z1006 20),(R Z4906 u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1762 u106 106),(R (R (R Z5692 u63 63) u106 106) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2512 113),Z6560,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3876,(R (R Z7456 u16 16) u80 80),Z291⟩,⟨(R u20 Z1212 20),Z5058,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨Z2731,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z455,Z4355,Z7583,Z455⟩,⟨Z1400,Z5229,Z1400,Z1400⟩,⟨Z2157,Z6206,Z2157,Z2157⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6901,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z696,(R Z4739 u76 76),(R Z7709 u104 104),Z696⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5499,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2313 109),(R Z6398 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R (R Z7195 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R (R Z7408 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1108,(R (R (R Z4936 u63 63) u76 76) u127 127),Z1108,Z1108⟩,⟨Z1815,Z5743,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z6618 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4047 u63 63) u127 127),(R (R Z7474 u16 16) u80 80),(R Z325 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1957,(R (R Z6042 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2779,(R Z6805 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4470,(R Z7641 u88 88),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1421 20),Z5264,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2220,(R (R Z6294 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3019,(R (R Z6942 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R Z774 u80 80),Z4769,Z7736,(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5544 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2330 45),Z6432,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R Z7247 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z941 20),Z4822,(R Z7786 u64 64),(R u20 Z941 20)⟩,⟨(R Z1654 u88 88),(R Z5601 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2412 109),(R Z6476 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z226 65)⟩,⟨Z1154,(R Z4986 u76 76),Z1154,Z1154⟩,⟨Z1837,(R Z5838 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R Z6672 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z4147,(R Z7506 u88 88),Z356⟩,⟨Z1348,(R (R Z5147 u63 63) u127 127),Z1348,Z1348⟩,⟨(R (R u103 Z2028 103) u104 104),Z6090,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2844,Z6830,Z2844,Z2844⟩⟩,⟨⟨Z567,Z4575,(R Z7667 u88 88),Z567⟩,⟨(R u29 Z1468 29),Z5426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,(R (R Z6330 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7338 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z994 20),(R (R Z4867 u63 63) u127 127),Z7819,(R u20 Z994 20)⟩,⟨Z1730,(R (R Z5646 u63 63) u127 127),Z1730,Z1730⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6530 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z276,Z3830,(R (R Z7444 u16 16) u80 80),Z276⟩,⟨(R Z1198 u88 88),(R Z5023 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1867 u104 104),Z5978,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2666,Z6757,Z2666,Z2666⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4239,Z7552,(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,(R (R Z5182 u63 63) u127 127),Z1383,Z1383⟩,⟨(R Z2055 u39 39),Z6158,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6855 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4672 u63 63) u106 106) u127 127),Z7692,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5466 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6362,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3317,(R Z7136 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R Z7387 u64 64),(R u1 Z100 1)⟩,⟨(R u20 Z1010 20),(R Z4912 u76 76),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1786 u39 39),(R (R Z5701 u63 63) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),(R Z6572 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z295,Z3881,(R (R (R Z7461 u16 16) u80 80) u104 104),Z295⟩,⟨Z1216,Z5064,Z1216,Z1216⟩,⟨Z1934,Z6014,Z1934,Z1934⟩,⟨(R u62 Z2748 62),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z471,Z4370,(R (R Z7611 u64 64) u104 104),Z471⟩,⟨Z1408,(R Z5240 u106 106),Z1408,Z1408⟩,⟨Z2161,Z6224,Z2161,Z2161⟩,⟨(R u60 Z2962 60),(R Z6920 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4745 u76 76),Z7716,(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z6408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R (R Z7412 u16 16) u80 80),Z141⟩,⟨Z1116,(R (R Z4959 u76 76) u106 106),Z1116,Z1116⟩,⟨Z1821,Z5757,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,(R Z4070 u76 76),(R (R (R Z7478 u16 16) u64 64) u80 80),Z331⟩,⟨Z1307,Z5110,Z1307,Z1307⟩,⟨Z1970,Z6052,Z1970,Z1970⟩,⟨(R Z2784 u126 126),Z6811,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z522,(R (R Z4512 u63 63) u127 127),(R Z7645 u88 88),Z522⟩,⟨Z1425,Z5279,Z1425,Z1425⟩,⟨Z2225,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2225,Z2225⟩,⟨(R (R Z3047 u124 124) u127 127),Z6948,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4775,(R Z7743 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5554,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3422,(R Z7266 u104 104),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R Z7277 u64 64),(R u1 Z4 1)⟩,⟨Z883,Z4800,(R Z7753 u64 64),Z883⟩,⟨(R u93 Z1593 93),(R Z5568 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6454 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z163,Z3715,(R (R Z7417 u16 16) u80 80),Z163⟩,⟨Z1128,(R Z4968 u76 76),Z1128,Z1128⟩,⟨Z1826,Z5779,Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6640,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4094 u76 76) u106 106),(R (R Z7486 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1327,(R Z5120 u106 106),Z1327,Z1327⟩,⟨Z1975,Z6064,Z1975,Z1975⟩,⟨(R Z2810 u39 39),(R Z6818 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z551,(R (R Z4550 u63 63) u127 127),(R Z7653 u88 88),Z551⟩,⟨(R u20 Z1430 20),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2236,(R (R Z6310 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 Z3055 60),(R Z6979 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R (R Z7305 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z980,Z4838,(R (R Z7802 u64 64) u104 104),Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5610 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z6490 u64 64) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z247,Z3767,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z247⟩,⟨Z1170,(R Z5003 u76 76),Z1170,Z1170⟩,⟨Z1847,(R (R (R Z5849 u63 63) u106 106) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6714,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,(R Z4163 u106 106),Z7517,Z365⟩,⟨Z1355,(R (R Z5156 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2044,(R (R Z6110 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2853,Z6837,Z2853,Z2853⟩⟩,⟨⟨Z575,Z4607,(R Z7674 u88 88),Z575⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2254 60),(R (R Z6340 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,Z7344,(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R Z4884 u106 106),(R Z7826 u64 64),(R u20 Z999 20)⟩,⟨Z1737,(R (R Z5662 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6542,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z284,Z3861,(R (R Z7449 u16 16) u80 80),Z284⟩,⟨Z1205,(R (R (R (R Z5041 u63 63) u76 76) u106 106) u127 127),Z1205,Z1205⟩,⟨(R u45 Z1880 45),Z5988,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6771 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4316,(R Z7567 u88 88),(R u1 Z414 1)⟩,⟨Z1390,Z5211,Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z6182,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4719 u63 63) u127 127),Z7700,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5477,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z6378,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,Z7177,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z113,Z3651,(R (R Z7401 u16 16) u80 80),Z113⟩,⟨(R u93 Z1076 93),(R Z4923 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5720,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,(R Z6600 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3994,(R (R (R Z7466 u16 16) u80 80) u104 104),Z300⟩,⟨Z1221,(R (R Z5072 u63 63) u127 127),Z1221,Z1221⟩,⟨Z1945,(R Z6026 u64 64),Z1945,Z1945⟩,⟨Z2757,(R (R Z6791 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z491,(R (R Z4418 u63 63) u127 127),(R Z7633 u88 88),Z491⟩,⟨Z1413,Z5249,Z1413,Z1413⟩,⟨Z2199,Z6242,Z2199,Z2199⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6935 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4753,(R Z7722 u64 64),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R Z6418 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R (R Z7230 u88 88) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,(R Z7291 u64 64),(R u65 Z19 65)⟩,⟨Z927,Z4807,(R Z7769 u104 104),Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5576 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6462 u88 88) u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3733,(R (R Z7421 u16 16) u80 80),(R Z189 u76 76)⟩,⟨(R Z1142 u88 88),(R Z4974 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1830,(R Z5797 u106 106),Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z6652 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,(R Z4104 u76 76),Z7494,Z343⟩,⟨Z1335,(R Z5131 u106 106),Z1335,Z1335⟩,⟨(R u103 Z2021 103),Z6074,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,(R Z6822 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z557,Z4555,(R (R Z7660 u88 88) u104 104),Z557⟩,⟨Z1440,(R (R Z5306 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2240,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2240,Z2240⟩,⟨(R u60 Z3062 60),Z6987,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,Z7314,(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R Z4852 u106 106),(R (R Z7807 u64 64) u104 104),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5621,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6500,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3816,(R (R Z7437 u16 16) u80 80),Z261⟩,⟨Z1190,(R (R (R Z5011 u63 63) u76 76) u127 127),Z1190,Z1190⟩,⟨Z1854,Z5954,Z1854,Z1854⟩,⟨Z2626,(R (R Z6733 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4186 u63 63) u127 127),Z7532,(R Z374 u16 16)⟩,⟨Z1359,(R (R Z5164 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2048,Z6126,Z2048,Z2048⟩,⟨(R Z2865 u64 64),Z6842,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z585,(R Z4649 u106 106),(R (R Z7681 u64 64) u88 88),Z585⟩,⟨(R u93 Z1485 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2258 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3310,(R (R Z7080 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z7352 u64 64),(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),(R (R Z4893 u63 63) u127 127),Z7834,(R u20 Z1003 20)⟩,⟨(R Z1759 u106 106),Z5674,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2509 113),Z6550,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z288,Z3873,(R (R (R Z7453 u16 16) u80 80) u104 104),Z288⟩,⟨Z1209,(R Z5047 u76 76),Z1209,Z1209⟩,⟨(R u109 Z1906 109),(R Z5998 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z6778 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4331,(R Z7575 u88 88),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5221 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨(R u113 Z2939 113),Z6869,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4736 u76 76),(R Z7705 u104 104),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),Z6386,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3331,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R (R Z7405 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1091,(R Z4931 u76 76),Z1091,Z1091⟩,⟨(R u103 Z1808 103),(R (R (R Z5737 u63 63) u106 106) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),(R Z6610 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z317,Z4035,(R (R Z7471 u16 16) u80 80),Z317⟩,⟨(R u93 Z1281 93),(R Z5095 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1949,Z6036,Z1949,Z1949⟩,⟨Z2772,Z6799,Z2772,Z2772⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4466 u63 63) u127 127),(R Z7638 u88 88),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1418 20),(R Z5261 u106 106),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2212,Z6276,Z2212,Z2212⟩,⟨Z2999,(R (R Z6939 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z771 u80 80),(R Z4761 u106 106),(R Z7731 u64 64),(R Z771 u80 80)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z6426,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,(R Z7235 u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R (R Z7296 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z933 u84 84),Z4815,Z7776,(R Z933 u84 84)⟩,⟨Z1639,Z5587,Z1639,Z1639⟩,⟨(R u45 Z2395 45),(R Z6470 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3758,(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R Z193 u76 76) u84 84)⟩,⟨Z1146,(R Z4980 u76 76),Z1146,Z1146⟩,⟨Z1834,Z5807,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6664,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,(R (R (R Z4120 u63 63) u76 76) u127 127),(R Z7500 u64 64),Z347⟩,⟨Z1345,(R Z5141 u106 106),Z1345,Z1345⟩,⟨(R (R u103 Z2025 103) u104 104),Z6082,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2840,(R Z6826 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z561 u76 76),(R Z4563 u106 106),(R (R Z7664 u88 88) u104 104),(R Z561 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5421,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2244,(R (R Z6326 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u60 Z3072 60),Z7017,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z7324 u104 104),(R u1 Z41 1)⟩,⟨(R u20 Z991 20),Z4859,(R (R Z7816 u64 64) u104 104),(R u20 Z991 20)⟩,⟨Z1712,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1712,Z1712⟩,⟨(R Z2482 u104 104),Z6512,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z267,Z3823,(R (R Z7441 u16 16) u80 80),Z267⟩,⟨(R Z1195 u88 88),(R Z5017 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1864,(R (R Z5972 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6752 u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z380,Z4195,(R Z7538 u64 64),Z380⟩,⟨Z1376,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1376,Z1376⟩,⟨(R Z2052 u39 39),Z6148,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2871,Z6849,Z2871,Z2871⟩⟩,⟨⟨Z589,(R (R (R Z4669 u63 63) u106 106) u127 127),(R Z7689 u104 104),Z589⟩,⟨(R u93 Z1489 93),Z5460,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2262 60),(R Z6356 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7113 u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R (R Z7376 u64 64) u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z1007 20),(R Z4907 u76 76),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1763 u106 106),Z5694,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2513 113),Z6562,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z292,Z3877,(R (R Z7458 u16 16) u80 80),Z292⟩,⟨(R u20 Z1213 20),Z5059,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1925,Z6006,Z1925,Z1925⟩,⟨Z2734,(R (R Z6782 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4356,(R Z7596 u64 64),Z459⟩,⟨Z1402,Z5230,Z1402,Z1402⟩,⟨Z2158,Z6210,Z2158,Z2158⟩,⟨(R u62 Z2952 62),(R (R Z6902 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z714,(R Z4741 u76 76),(R (R Z7711 u64 64) u104 104),Z714⟩,⟨(R u29 Z1505 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),(R Z6402 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R (R Z7197 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R (R Z7409 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1111,(R Z4952 u76 76),Z1111,Z1111⟩,⟨Z1818,(R (R Z5746 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R Z6620 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z328,(R (R Z4048 u63 63) u127 127),(R (R Z7475 u16 16) u80 80),Z328⟩,⟨(R u93 Z1293 93),Z5104,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,Z6046,Z1967,Z1967⟩,⟨(R Z2781 u126 126),(R Z6806 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z512,Z4476,(R (R Z7642 u64 64) u88 88),Z512⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5267 u63 63) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2222,(R (R Z6296 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3041,(R (R Z6943 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z776,Z4770,(R Z7740 u64 64),Z776⟩,⟨(R u29 Z1564 29),(R (R Z5550 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z6434,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3403,Z7254,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R (R Z7300 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z953,(R (R Z4825 u63 63) u127 127),Z7788,Z953⟩,⟨(R Z1655 u80 80),Z5602,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6480 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z227 65)⟩,⟨Z1155,(R (R (R Z4990 u63 63) u76 76) u127 127),Z1155,Z1155⟩,⟨Z1838,(R Z5839 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z4151,(R Z7507 u88 88),Z357⟩,⟨Z1349,Z5148,Z1349,Z1349⟩,⟨(R u103 Z2029 103),Z6092,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,(R Z6831 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z568,(R (R Z4587 u63 63) u127 127),(R Z7668 u88 88),Z568⟩,⟨(R u29 Z1469 29),Z5427,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2248 60),(R (R Z6332 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7339 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z995 20),(R Z4869 u106 106),Z7820,(R u20 Z995 20)⟩,⟨Z1733,(R (R Z5649 u63 63) u127 127),Z1733,Z1733⟩,⟨(R (R Z2487 u80 80) u104 104),Z6534,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z277,Z3854,(R (R (R Z7445 u16 16) u80 80) u104 104),Z277⟩,⟨(R Z1199 u88 88),(R (R (R Z5028 u63 63) u76 76) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1869 u104 104),Z5980,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2675 u124 124),(R Z6763 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4250 u63 63) u127 127),Z7553,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1384,Z5183,Z1384,Z1384⟩,⟨Z2056,(R Z6168 u64 64),Z2056,Z2056⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6856 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4691 u63 63) u127 127),Z7694,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6364,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,Z7388,(R u1 Z101 1)⟩,⟨(R u20 Z1014 20),(R Z4915 u76 76),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1787 u39 39),(R (R Z5704 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),Z6578,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z296,(R Z3975 u76 76),(R (R (R Z7462 u16 16) u80 80) u104 104),Z296⟩,⟨Z1217,(R Z5066 u106 106),Z1217,Z1217⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨(R u62 Z2749 62),(R (R Z6786 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z472,Z4386,Z7612,Z472⟩,⟨Z1409,Z5243,Z1409,Z1409⟩,⟨Z2162,Z6226,Z2162,Z2162⟩,⟨(R u62 Z2963 62),Z6925,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4746 u76 76),(R Z7717 u64 64),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5525 u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2318 109),Z6410,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,Z7212,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3707,(R (R Z7413 u16 16) u80 80),(R u20 Z147 20)⟩,⟨Z1117,(R Z4961 u76 76),Z1117,Z1117⟩,⟨Z1822,(R (R Z5760 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,(R Z4074 u76 76),(R (R Z7480 u16 16) u80 80),Z332⟩,⟨Z1316,Z5111,Z1316,Z1316⟩,⟨(R Z1971 u104 104),(R Z6054 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2785 u126 126),Z6812,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z531,Z4513,(R Z7647 u88 88),Z531⟩,⟨(R u60 Z1426 60),Z5281,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2229,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),Z6952,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4777 u106 106),(R Z7746 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5555,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6444,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3427,(R Z7269 u104 104),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z7278,(R u1 Z6 1)⟩,⟨(R u20 Z894 20),Z4802,(R Z7758 u64 64),(R u20 Z894 20)⟩,⟨Z1606,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2357 109),(R Z6456 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3716,(R (R Z7418 u16 16) u80 80),Z174⟩,⟨Z1138,(R Z4970 u76 76),Z1138,Z1138⟩,⟨Z1827,(R (R Z5782 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6644,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,(R (R Z4095 u76 76) u106 106),(R (R (R Z7487 u16 16) u64 64) u80 80),Z340⟩,⟨Z1329,Z5122,Z1329,Z1329⟩,⟨(R Z1976 u104 104),Z6066,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6819 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,(R (R Z4551 u63 63) u127 127),(R Z7655 u88 88),Z554⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5298,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2237,(R (R Z6312 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u60 Z3056 60),(R Z6980 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z981,Z4844,(R Z7803 u104 104),Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5616 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z6492 u64 64) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z249,Z3773,(R (R Z7434 u16 16) u80 80),Z249⟩,⟨Z1172,(R (R Z5005 u76 76) u106 106),Z1172,Z1172⟩,⟨Z1848,(R (R Z5856 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6715,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,(R Z4164 u106 106),Z7519,Z366⟩,⟨Z1356,(R Z5158 u106 106),Z1356,Z1356⟩,⟨Z2045,Z6118,Z2045,Z2045⟩,⟨Z2856,(R Z6838 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z579,Z4608,(R Z7675 u88 88),Z579⟩,⟨(R u29 Z1477 29),Z5439,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2255,(R (R Z6342 u16 16) u80 80),Z2255,Z2255⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,Z7346,(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),(R Z4885 u106 106),Z7830,(R u20 Z1000 20)⟩,⟨Z1750,Z5666,Z1750,Z1750⟩,⟨(R u113 Z2506 113),Z6544,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3864,(R (R Z7450 u16 16) u80 80),Z285⟩,⟨(R u20 Z1206 20),(R Z5042 u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1894 u39 39),Z5990,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6772,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z429,Z4318,(R Z7571 u88 88),Z429⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨(R u109 Z2128 109),Z6184,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z6863,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4720 u63 63) u127 127),Z7702,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2299 45),Z6380,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R Z7180 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R (R Z7402 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z4926 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1797 103),(R (R Z5724 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2523 49),(R Z6604 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z306,Z4011,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z306⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨Z1946,(R Z6028 u64 64),Z1946,Z1946⟩,⟨Z2763,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z502,(R (R Z4420 u63 63) u127 127),(R (R Z7635 u88 88) u104 104),Z502⟩,⟨Z1414,Z5253,Z1414,Z1414⟩,⟨Z2207,(R Z6246 u88 88),Z2207,Z2207⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6936 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4754,Z7723,(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5533,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),(R Z6420 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R Z7231 u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7293 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z930 u84 84),Z4809,(R Z7770 u104 104),(R Z930 u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5577,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2382,(R (R Z6464 u88 88) u104 104),Z2382,Z2382⟩⟩,⟨⟨(R Z190 u84 84),Z3735,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z190 u84 84)⟩,⟨(R Z1143 u88 88),(R Z4975 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1831,(R Z5798 u106 106),Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4117 u63 63) u76 76) u127 127),Z7496,(R u103 Z344 103)⟩,⟨Z1336,Z5133,Z1336,Z1336⟩,⟨(R u103 Z2022 103),Z6076,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R Z6823 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z558,Z4556,(R (R Z7661 u88 88) u104 104),Z558⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5309 u63 63) u127 127),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2241,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2241,Z2241⟩,⟨(R u60 Z3066 60),Z6989,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7315,(R u1 Z37 1)⟩,⟨(R Z986 u84 84),Z4854,(R Z7808 u104 104),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5624 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6502 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3817,(R (R Z7438 u16 16) u80 80),Z262⟩,⟨Z1191,(R (R Z5014 u76 76) u106 106),Z1191,Z1191⟩,⟨Z1858,Z5962,Z1858,Z1858⟩,⟨Z2628,(R Z6736 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4187 u63 63) u127 127),Z7533,(R Z375 u16 16)⟩,⟨Z1360,(R Z5172 u106 106),Z1360,Z1360⟩,⟨Z2049,Z6130,Z2049,Z2049⟩,⟨(R Z2866 u64 64),Z6843,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4652 u106 106),(R (R Z7686 u64 64) u88 88),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),Z5455,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2259 60),Z6350,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,Z7360,(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),(R (R Z4897 u63 63) u127 127),(R Z7836 u64 64),(R u20 Z1004 20)⟩,⟨(R Z1760 u106 106),(R (R Z5679 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2510 113),Z6552,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3874,(R (R Z7454 u16 16) u80 80),Z289⟩,⟨Z1210,(R (R (R Z5050 u63 63) u76 76) u127 127),Z1210,Z1210⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6000 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4334,(R (R Z7577 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1395,Z5224,Z1395,Z1395⟩,⟨Z2152,Z6192,Z2152,Z2152⟩,⟨Z2942,(R Z6873 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z694 u16 16),(R Z4737 u76 76),(R Z7706 u104 104),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z6388,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,(R (R Z7191 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R (R Z7406 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1095,(R Z4932 u76 76),Z1095,Z1095⟩,⟨(R u103 Z1809 103),Z5739,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),(R Z6612 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4036,(R (R Z7472 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,Z6038,Z1950,Z1950⟩,⟨Z2773,Z6801,Z2773,Z2773⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4467 u63 63) u127 127),(R Z7639 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨Z1419,Z5262,Z1419,Z1419⟩,⟨Z2217,Z6286,Z2217,Z2217⟩,⟨(R u60 Z3007 60),(R (R Z6940 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z772 u80 80),Z4764,(R Z7732 u64 64),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3393,Z7241,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R (R Z7297 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z934,Z4817,(R Z7781 u64 64),Z934⟩,⟨Z1645,Z5593,Z1645,Z1645⟩,⟨(R u109 Z2409 109),(R Z6472 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R Z4981 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1835,(R (R Z5810 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z4123,(R Z7501 u88 88),Z353⟩,⟨Z1346,Z5143,Z1346,Z1346⟩,⟨(R (R u103 Z2026 103) u104 104),Z6084,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2841,(R (R Z6828 u64 64) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z562 u76 76),(R Z4564 u106 106),(R (R Z7665 u88 88) u104 104),(R Z562 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5422,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2245 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7028,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R (R Z7335 u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R u20 Z992 20),(R Z4861 u106 106),(R (R Z7817 u64 64) u104 104),(R u20 Z992 20)⟩,⟨Z1723,(R (R Z5642 u63 63) u127 127),Z1723,Z1723⟩,⟨(R (R Z2483 u80 80) u104 104),Z6518,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z270,Z3827,(R (R Z7442 u16 16) u80 80),Z270⟩,⟨(R Z1196 u88 88),(R (R (R Z5020 u63 63) u76 76) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1865 u104 104),Z5974,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6753,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4219,Z7546,(R (R Z400 u80 80) u88 88)⟩,⟨Z1380,Z5178,Z1380,Z1380⟩,⟨(R Z2053 u39 39),Z6154,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2877,Z6850,Z2877,Z2877⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4670 u63 63) u106 106) u127 127),Z7690,(R Z590 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,Z6358,Z2273,Z2273⟩,⟨(R (R Z3315 u124 124) u127 127),Z7123,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R Z7382 u64 64),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),(R Z4908 u76 76),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1765,(R (R Z5697 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6564,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z293,Z3878,(R (R Z7459 u16 16) u80 80),Z293⟩,⟨(R u20 Z1214 20),Z5060,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1928,Z6008,Z1928,Z1928⟩,⟨(R u62 Z2736 62),(R (R Z6783 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z460,(R (R Z4366 u63 63) u127 127),(R Z7605 u104 104),Z460⟩,⟨Z1403,Z5231,Z1403,Z1403⟩,⟨Z2159,Z6212,Z2159,Z2159⟩,⟨(R u62 (R u60 Z2958 60) 62),Z6910,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4742 u76 76),Z7712,(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),(R Z6404 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3349,(R (R Z7199 u16 16) u80 80),Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1113,(R Z4953 u76 76),Z1113,Z1113⟩,⟨Z1819,(R (R Z5749 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2549 113),(R Z6622 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z329,(R Z4051 u76 76),(R (R Z7476 u16 16) u80 80),Z329⟩,⟨(R u93 Z1299 93),(R Z5108 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,Z6048,Z1968,Z1968⟩,⟨(R Z2782 u126 126),Z6807,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z518,Z4496,(R Z7643 u88 88),Z518⟩,⟨(R u60 Z1423 60),Z5271,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2223,(R (R Z6298 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3045,(R (R Z6944 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4772,(R Z7741 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5552 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6436,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3417,Z7262,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7301 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z954,Z4829,(R Z7797 u104 104),Z954⟩,⟨(R (R Z1656 u80 80) u88 88),Z5603,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2421 109),(R Z6482 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z232 65)⟩,⟨Z1158,(R Z4991 u76 76),Z1158,Z1158⟩,⟨Z1839,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1839,Z1839⟩,⟨(R u113 Z2605 113),Z6694,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z4152,(R Z7509 u88 88),Z359⟩,⟨Z1350,(R Z5150 u106 106),Z1350,Z1350⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨Z2847,Z6832,Z2847,Z2847⟩⟩,⟨⟨Z569,(R (R Z4588 u63 63) u127 127),(R Z7669 u88 88),Z569⟩,⟨(R u29 Z1470 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2249,(R (R Z6334 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7340 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z996 20),Z4870,Z7821,(R u20 Z996 20)⟩,⟨Z1734,(R Z5656 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3858,(R (R Z7446 u16 16) u80 80),Z281⟩,⟨(R u20 Z1202 20),(R (R Z5036 u76 76) u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1870 u104 104),(R Z5982 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6764 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4251 u63 63) u127 127),(R Z7556 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R (R Z5186 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2083,(R (R Z6174 u16 16) u80 80),Z2083,Z2083⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6857 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4692 u63 63) u127 127),(R Z7696 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5474 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6366,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3319,Z7164,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R (R Z7398 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1042,(R Z4916 u76 76),Z1042,Z1042⟩,⟨(R Z1788 u39 39),(R (R Z5716 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6580,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z297,Z3979,(R (R (R Z7463 u16 16) u80 80) u104 104),Z297⟩,⟨(R u20 Z1218 20),Z5067,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨Z2750,(R (R Z6787 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z475,Z4388,Z7618,Z475⟩,⟨Z1410,(R (R Z5246 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2189,(R (R Z6234 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u62 Z2965 62),(R (R Z6932 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z722,(R Z4747 u76 76),Z7718,Z722⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5526,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R Z7219 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3708,(R (R Z7414 u16 16) u80 80),(R u20 Z158 20)⟩,⟨Z1119,(R Z4962 u76 76),Z1119,Z1119⟩,⟨Z1823,(R Z5769 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4078 u76 76),(R (R Z7481 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1321,(R (R Z5114 u63 63) u127 127),Z1321,Z1321⟩,⟨(R Z1972 u104 104),(R Z6056 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2786 u126 126),Z6813,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z532,Z4515,(R Z7649 u88 88),Z532⟩,⟨(R u20 Z1427 20),(R (R Z5284 u63 63) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2231,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2231,Z2231⟩,⟨(R Z3049 u124 124),(R Z6971 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4780,(R (R Z7747 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),(R Z6448 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3432,(R Z7270 u104 104),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R Z7282 u64 64),(R u1 Z8 1)⟩,⟨Z908,Z4804,Z7760,Z908⟩,⟨(R Z1627 u16 16),Z5572,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2359 109),(R Z6458 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z180,Z3718,(R (R Z7419 u16 16) u80 80),Z180⟩,⟨Z1139,(R (R Z4972 u76 76) u106 106),Z1139,Z1139⟩,⟨Z1828,(R (R Z5785 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6648,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4096 u76 76) u106 106),(R Z7489 u88 88),(R u103 Z341 103)⟩,⟨Z1330,Z5123,Z1330,Z1330⟩,⟨(R u103 Z2016 103),(R Z6070 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,(R Z6820 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z555,(R (R Z4552 u63 63) u127 127),(R Z7657 u88 88),Z555⟩,⟨(R u60 Z1432 60),Z5299,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2238,(R (R Z6314 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u60 Z3060 60),Z6982,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z7307,(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R (R Z4848 u63 63) u127 127),(R Z7804 u104 104),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5618 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6494,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3810,(R (R Z7435 u16 16) u80 80),Z255⟩,⟨Z1186,(R Z5006 u76 76),Z1186,Z1186⟩,⟨Z1852,(R (R Z5859 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,Z4175,Z7524,Z369⟩,⟨Z1357,Z5160,Z1357,Z1357⟩,⟨Z2046,Z6120,Z2046,Z2046⟩,⟨Z2859,(R Z6840 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z580,(R (R Z4619 u63 63) u127 127),(R (R Z7677 u64 64) u88 88),Z580⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5442 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2256 60),(R (R Z6344 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7077 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,Z7350,(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),(R (R (R Z4888 u63 63) u106 106) u127 127),(R Z7832 u64 64),(R u20 Z1001 20)⟩,⟨Z1751,(R (R Z5671 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z6546,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,Z3866,(R (R Z7451 u16 16) u80 80),Z286⟩,⟨(R u20 Z1207 20),(R Z5043 u76 76),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5992,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z6776,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4322,(R Z7572 u88 88),(R u65 Z434 65)⟩,⟨Z1392,Z5216,Z1392,Z1392⟩,⟨(R Z2133 u106 106),(R Z6186 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2933 113),Z6864,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z7703,Z671⟩,⟨(R u93 Z1499 93),(R Z5489 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),Z6382,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3327,Z7181,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R Z4927 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1798 103),(R Z5733 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),(R Z6606 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z308,Z4016,(R (R Z7468 u16 16) u80 80),Z308⟩,⟨(R u29 Z1255 29),Z5090,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z6032,Z1947,Z1947⟩,⟨Z2764,(R Z6794 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z506 u76 76),(R Z4442 u106 106),(R Z7636 u88 88),(R Z506 u76 76)⟩,⟨Z1416,Z5254,Z1416,Z1416⟩,⟨Z2209,Z6254,Z2209,Z2209⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6937 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4755,(R Z7726 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5535 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6422,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,(R Z7232 u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R Z7294 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z931 u84 84),(R (R Z4812 u63 63) u127 127),(R Z7771 u104 104),(R Z931 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5580 u63 63) u127 127),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),(R Z6466 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3737,(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1144 u88 88),(R (R (R Z4978 u63 63) u76 76) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1832,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6658,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4118 u63 63) u76 76) u127 127),Z7498,(R u103 Z345 103)⟩,⟨Z1341,(R (R Z5137 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u103 Z2023 103),Z6078,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2832 103),(R Z6824 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4561 u106 106),(R (R Z7662 u88 88) u104 104),(R Z559 u76 76)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5419,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2242,(R (R Z6322 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u60 Z3067 60),Z6994,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,Z7317,(R u1 Z39 1)⟩,⟨Z988,Z4855,(R Z7809 u104 104),Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5632 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,(R Z6504 u104 104),Z2467,Z2467⟩⟩,⟨⟨Z263,Z3818,(R (R Z7439 u16 16) u80 80),Z263⟩,⟨Z1192,(R Z5015 u76 76),Z1192,Z1192⟩,⟨Z1859,Z5966,Z1859,Z1859⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6748,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4188 u63 63) u127 127),Z7536,(R Z377 u16 16)⟩,⟨Z1374,(R Z5173 u106 106),Z1374,Z1374⟩,⟨Z2050,(R Z6138 u104 104),Z2050,Z2050⟩,⟨Z2867,(R Z6847 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z587 u16 16),(R Z4659 u106 106),(R (R Z7687 u64 64) u88 88),(R Z587 u16 16)⟩,⟨(R u93 Z1487 93),Z5458,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2260,Z6352,Z2260,Z2260⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7107 u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7370 u104 104),Z88⟩,⟨(R u20 Z1005 20),(R (R Z4900 u63 63) u127 127),Z7840,(R u20 Z1005 20)⟩,⟨Z1761,(R Z5688 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z6554,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3875,(R (R Z7455 u16 16) u80 80),Z290⟩,⟨Z1211,(R (R (R Z5053 u63 63) u76 76) u127 127),Z1211,Z1211⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6002,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4336,Z7582,(R u65 Z447 65)⟩,⟨Z1396,(R Z5228 u106 106),Z1396,Z1396⟩,⟨Z2156,(R Z6202 u104 104),Z2156,Z2156⟩,⟨Z2946,(R (R Z6886 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),(R Z4738 u76 76),(R Z7707 u104 104),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6392,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3335,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,(R (R Z7407 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1107,(R Z4933 u76 76),Z1107,Z1107⟩,⟨(R u103 Z1810 103),(R (R Z5742 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),(R Z6616 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4046 u63 63) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z323 u39 39)⟩,⟨(R u93 Z1287 93),Z5098,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1956,(R (R Z6041 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2776,Z6803,Z2776,Z2776⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4468 u63 63) u127 127),(R Z7640 u88 88),(R Z510 u106 106)⟩,⟨(R u60 Z1420 60),Z5263,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2219,(R Z6292 u64 64),Z2219,Z2219⟩,⟨(R u60 Z3009 60),(R (R Z6941 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4767 u63 63) u127 127),Z7734,(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5542,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,⟨Z3394,Z7245,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R (R Z7298 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z936,(R Z4819 u106 106),Z7782,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5597 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6474 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z221 65)⟩,⟨Z1148,(R Z4985 u76 76),Z1148,Z1148⟩,⟨Z1836,(R (R Z5813 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2602 113),(R Z6670 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z4134,(R Z7505 u88 88),Z354⟩,⟨Z1347,Z5144,Z1347,Z1347⟩,⟨(R (R u103 Z2027 103) u104 104),Z6086,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2843,Z6829,Z2843,Z2843⟩⟩,⟨⟨(R Z563 u76 76),Z4568,(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z563 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5424 u106 106),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2246,(R (R Z6329 u16 16) u80 80),Z2246,Z2246⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7035 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7336 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z993 20),Z4864,Z7818,(R u20 Z993 20)⟩,⟨Z1729,Z5643,Z1729,Z1729⟩,⟨(R (R Z2485 u80 80) u104 104),Z6524,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z275,Z3829,(R (R (R Z7443 u16 16) u64 64) u80 80),Z275⟩,⟨(R Z1197 u88 88),(R (R Z5022 u76 76) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1866 u104 104),Z5976,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,(R Z6756 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4227 u106 106),Z7547,(R (R Z401 u80 80) u104 104)⟩,⟨Z1381,Z5179,Z1381,Z1381⟩,⟨(R Z2054 u39 39),Z6156,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6851,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4671 u63 63) u106 106) u127 127),Z7691,(R Z591 u16 16)⟩,⟨(R u93 Z1491 93),Z5464,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6360,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7125,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,Z7383,(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),(R Z4911 u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1785,Z5698,Z1785,Z1785⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z294,Z3879,(R (R (R Z7460 u16 16) u64 64) u80 80),Z294⟩,⟨Z1215,Z5062,Z1215,Z1215⟩,⟨Z1930,Z6012,Z1930,Z1930⟩,⟨(R u62 Z2742 62),(R (R Z6784 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z466,(R (R Z4368 u63 63) u127 127),(R Z7607 u104 104),Z466⟩,⟨Z1407,(R (R Z5234 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2160,Z6222,Z2160,Z2160⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z6917 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4744 u76 76) u106 106),Z7715,(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5516,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2316 109),Z6406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,(R (R Z7200 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z1114,(R Z4957 u76 76),Z1114,Z1114⟩,⟨Z1820,(R Z5754 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R Z6624 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4062 u76 76),(R (R Z7477 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1304,Z5109,Z1304,Z1304⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨Z2783,Z6808,Z2783,Z2783⟩⟩,⟨⟨Z519,(R (R Z4510 u63 63) u127 127),(R (R Z7644 u88 88) u104 104),Z519⟩,⟨(R u20 Z1424 20),(R (R Z5276 u63 63) u127 127),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2224,(R (R Z6300 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4773,(R Z7742 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5553,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6438,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3418,(R Z7265 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R (R Z7302 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z962,(R Z4831 u106 106),(R Z7798 u104 104),Z962⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5607 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6484 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z233 65)⟩,⟨Z1167,(R Z4997 u76 76),Z1167,Z1167⟩,⟨Z1840,(R Z5843 u106 106),Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z6704,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z4155,(R (R Z7511 u64 64) u88 88),Z360⟩,⟨Z1353,Z5152,Z1353,Z1353⟩,⟨Z2042,Z6096,Z2042,Z2042⟩,⟨Z2850,Z6833,Z2850,Z2850⟩⟩,⟨⟨Z573,(R Z4595 u106 106),(R (R Z7672 u64 64) u88 88),Z573⟩,⟨(R u29 Z1471 29),Z5434,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2252 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R Z7341 u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),Z4872,(R Z7822 u64 64),(R u20 Z997 20)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u49 Z2495 49),(R Z6538 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z282,Z3859,(R (R Z7447 u16 16) u80 80),Z282⟩,⟨Z1203,(R (R Z5037 u76 76) u106 106),Z1203,Z1203⟩,⟨Z1871,(R Z5984 u88 88),Z1871,Z1871⟩,⟨(R Z2677 u84 84),(R Z6767 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4252 u63 63) u127 127),Z7558,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1388,(R (R Z5189 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u45 Z2084 45),Z6178,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R Z6858 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4707 u63 63) u127 127),(R Z7697 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5475,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6368,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3320,(R (R Z7173 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R Z4917 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z5718 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6584,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z298,Z3980,(R (R (R Z7464 u16 16) u80 80) u104 104),Z298⟩,⟨(R u20 Z1219 20),Z5068,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1940,Z6022,Z1940,Z1940⟩,⟨(R u62 Z2751 62),(R (R Z6788 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z478,Z4404,(R Z7622 u64 64),Z478⟩,⟨Z1411,Z5247,Z1411,Z1411⟩,⟨Z2197,(R (R Z6236 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z6933 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z724,(R (R (R Z4750 u63 63) u76 76) u127 127),Z7720,Z724⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z6414,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R (R (R Z7415 u16 16) u80 80) u104 104),Z159⟩,⟨Z1120,(R (R (R Z4965 u63 63) u76 76) u127 127),Z1120,Z1120⟩,⟨Z1824,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6632,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,(R Z4083 u76 76),(R (R (R Z7482 u16 16) u64 64) u80 80),Z334⟩,⟨Z1322,Z5117,Z1322,Z1322⟩,⟨(R Z1973 u104 104),Z6058,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,Z6815,Z2787,Z2787⟩⟩,⟨⟨Z536,(R Z4527 u106 106),(R (R Z7651 u64 64) u88 88),Z536⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5292 u106 106),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2232,(R (R Z6306 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6975 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4783 u63 63) u127 127),Z7748,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5566 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6450 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3433,(R (R Z7271 u64 64) u104 104),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36451 ok36451)
