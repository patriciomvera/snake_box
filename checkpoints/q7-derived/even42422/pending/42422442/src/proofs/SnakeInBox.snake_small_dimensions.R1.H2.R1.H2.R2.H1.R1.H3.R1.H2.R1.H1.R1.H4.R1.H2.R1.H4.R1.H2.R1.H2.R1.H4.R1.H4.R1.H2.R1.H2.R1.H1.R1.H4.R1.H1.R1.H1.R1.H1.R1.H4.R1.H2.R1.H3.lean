import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087506460) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 936833944040112140) (lf 15369412773) (lf 15369412773)) (node (lf 128107132035209) (lf 7674593210272011567118) (lf 128107132035209) (lf 128107132035209)) (lf 16040943819)) (node (node (lf 13745036271621) (lf 13690830915) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040583335) (lf 1130534358420930582) (lf 16040583335) (lf 16040583335)) (node (lf 14295916691) (lf 13153894456) (lf 14295916691) (lf 14295916691)) (lf 8523800687)) (node (node (lf 10035389090457605734408) (lf 98966515908636) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1405154423445291032) (lf 1130512369932877872) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1827019) (lf 3178809)) (node (node (lf 31337759301641) (lf 8265096213702441074752) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 1130538762775740532) (lf 614467) (lf 614467)) (lf 1990891) (lf 3277175))) (node (node (node (lf 1335435) (lf 819749701120606252) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 85221681070094) (lf 15503646887) (lf 15503646887)) (node (lf 100344237589254090412032012) (lf 135249863294996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735143)) (node (node (lf 1006739467) (lf 1144037461594194016) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 2056280) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364932) (lf 13288276038) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3482023)) (node (node (lf 99516071190675) (lf 8264961087021922041886) (lf 99516071190675) (lf 99516071190675)) (node (lf 1400987) (lf 127553751547960) (lf 1400987) (lf 1400987)) (lf 761933) (lf 3293509)) (node (node (lf 10268868744) (lf 117661971955796) (lf 10268868744) (lf 10268868744)) (node (lf 117111747289221) (lf 127552476479496) (lf 117111747289221) (lf 117111747289221)) (lf 7852564517) (lf 86865915133968))) (node (node (node (lf 9463472261) (lf 1144013272338382900) (lf 9463472261) (lf 9463472261)) (node (lf 127555161325704) (lf 747682760227078164) (lf 127555161325704) (lf 127555161325704)) (node (lf 8707854109071898132620) (lf 891795195497594902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443547861)) (node (node (lf 95118293049483) (lf 12080021520) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 1130512369127571492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 135255903092846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408153)) (node (node (lf 7822230220957885309074) (lf 100067101294636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953559197) (lf 1130533261996294212) (lf 12953559197) (lf 12953559197)) (lf 1040479) (lf 3391829)) (node (node (lf 103914386137229) (lf 738675560167014408) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 96766418878476) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047274567) (lf 139646432993296))) (node (node (node (lf 2617434119) (lf 1144019869408149568) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577765) (lf 1098963531162615828) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 108862791794726) (lf 6510223437) (lf 6510223437)) (lf 16577781943)) (node (node (lf 10671480971) (lf 94568200896536) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 91269867700262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 936856480001851448) (lf 53332287348761) (lf 53332287348761)) (lf 3309861)) (node (node (lf 100615582834823) (lf 116560312827956) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819292319) (lf 1130538759688732742) (lf 12819292319) (lf 12819292319)) (lf 15101313232) (lf 3408225)) (node (node (lf 303139) (lf 1098963530357309448) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 1071933684510818316) (lf 48933166948361) (lf 48933166948361)) (lf 15503777959) (lf 13087473688)))) (node (node (node (node (lf 548871) (lf 819744752982736926) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 1062934733606715404) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476249747592) (lf 9076734911060837531662) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7315693645)) (node (node (lf 9740205143286557491204) (lf 14228414548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071953479747289230) (lf 16845668388) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48933972369477) (lf 15570108472) (lf 48933972369477) (lf 48933972369477)) (lf 1148555359906676926)) (node (node (lf 14161191059) (lf 9371810766343270563868) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 1044931880975925296) (lf 1564861) (lf 1564861)) (lf 2056403) (lf 3391803)) (node (node (lf 48929945329673) (lf 117660629778496) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 82472499068936) (lf 1663171) (lf 1663171)) (lf 1990819) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 954857689941966892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 936833944174329870) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 10066788374) (lf 112713566560397) (lf 112713566560397)) (lf 7986913395)) (node (node (lf 7453250302387237781643) (lf 702645106632753168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 16846258284) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 135253218738246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227913)) (node (node (lf 117110136283283) (lf 105563719991326) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 134150821412920) (lf 4362575925) (lf 4362575925)) (lf 15101305037) (lf 3260743)) (node (node (lf 221203) (lf 139652339056726) (lf 221203) (lf 221203)) (node (lf 8412670170696942895236) (lf 891787497708126216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241477) (lf 100066497314832))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 137998641856532) (lf 15772000427) (lf 15772000427)) (node (lf 5436399631) (lf 107763145932836) (lf 5436399631) (lf 5436399631)) (lf 2023543)) (node (node (lf 112711552835717) (lf 1144019866924613648) (lf 112711552835717) (lf 112711552835717)) (node (lf 846776247694688404) (lf 1071946881670430756) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976533143) (lf 8707755005684329529380) (lf 122609976533143) (lf 122609976533143)) (lf 3440925)) (node (node (lf 1237015) (lf 7822338316140471222316) (lf 1237015) (lf 1237015)) (node (lf 864795044384964764) (lf 1130538759554515012) (lf 864795044384964764) (lf 864795044384964764)) (lf 17114603743) (lf 3408215)) (node (node (lf 990895282651873420) (lf 137997836550152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259987013) (lf 114358605185036) (lf 57729259987013) (lf 57729259987013)) (lf 7986798663) (lf 711652308504789016))) (node (node (node (lf 10134560903) (lf 963880284506996808) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 747682760361295894) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 129753513033766) (lf 6510223377) (lf 6510223377)) (lf 16577896681)) (node (node (lf 26939175854093) (lf 8265006119719660945432) (lf 26939175854093) (lf 26939175854093)) (node (lf 135801968418967) (lf 1130533259983028262) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691760790363645214744) (lf 114355115524152) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227943)) (node (node (lf 100615985488007) (lf 8265006136212335362102) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325151) (lf 1071971070926241872) (lf 17114325151) (lf 17114325151)) (lf 827427) (lf 3309923)) (node (node (lf 1368227) (lf 1130484879725854732) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 90169483231246) (lf 57729796874249) (lf 57729796874249)) (lf 1621353597059760200) (lf 810737553593761820)))) (node (node (node (node (lf 1204357) (lf 918821190502998046) (lf 1204357) (lf 1204357)) (node (lf 1324114369164140578) (lf 698139315632504846) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13758980235) (lf 9932570644) (lf 13758980235) (lf 13758980235)) (lf 130307497500845)) (node (node (lf 110511187370119) (lf 14362632278) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 1269816) (lf 1450033) (lf 1450033)) (node (lf 64327403610133) (lf 108864805060676) (lf 64327403610133) (lf 64327403610133)) (lf 8523620417)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056381) (lf 1130537658700693552) (lf 2056381) (lf 2056381)) (lf 9224371956932425629850) (lf 3408193)) (node (node (lf 10330573028832560988180) (lf 116561655005256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412128261) (lf 90169080578056) (lf 46734412128261) (lf 46734412128261)) (lf 7315726437) (lf 3441021))) (node (node (node (lf 2483101701) (lf 819754099167117364) (lf 2483101701) (lf 2483101701)) (node (lf 15637815461) (lf 1071941932995690510) (lf 15637815461) (lf 15637815461)) (node (lf 130306960662733) (lf 10067050518) (lf 130306960662733) (lf 130306960662733)) (lf 16577880243)) (node (node (lf 24740152582149) (lf 774704900767711248) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308953267) (lf 16509747227) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 135253889826896) (lf 65426915254343) (lf 65426915254343)) (lf 3195149)) (node (node (lf 99516071190661) (lf 8265105202209998159902) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074925) (lf 891820488761327684) (lf 4094074925) (lf 4094074925)) (lf 14832738461) (lf 3391821)) (node (node (lf 1269907) (lf 2056219) (lf 1269907) (lf 1269907)) (node (lf 6912925767) (lf 936823495189987336) (lf 6912925767) (lf 6912925767)) (lf 15906676901) (lf 109964249595920))) (node (node (node (lf 13221666949) (lf 918839888039215168) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 936833944576983060) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862215) (lf 127554355527716) (lf 7449862215) (lf 7449862215)) (lf 13798732086115580952630)) (node (node (lf 918828891447050372) (lf 14227767312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 91269867438118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 882796792335859750) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408159)) (node (node (lf 47832447049751) (lf 117659287601196) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 138001997561926) (lf 4228309023) (lf 4228309023)) (lf 17114587295) (lf 3277145)) (node (node (lf 10551960965571011592206) (lf 1130512367248523272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120453641) (lf 134149814779916) (lf 44535120453641) (lf 44535120453641)) (lf 16577798375) (lf 864780748853870616))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 1130511268676403222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034097864) (lf 107763951239216) (lf 15034097864) (lf 15034097864)) (lf 2015464)) (node (node (lf 26939175837705) (lf 8265105198911463276568) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220161190) (lf 1130537658029604902) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 680011) (lf 1107993268392230980) (lf 680011) (lf 680011)) (lf 3326251)) (node (node (lf 7896026205551489900690) (lf 112162400469046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115624304816) (lf 138004547862616) (lf 106115624304816) (lf 106115624304816)) (lf 1925349) (lf 3260777)) (node (node (lf 10773132750418740527108) (lf 16845471756) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128106595147973) (lf 107761669537806) (lf 128106595147973) (lf 128106595147973)) (lf 15638257865) (lf 918823944650850332)))) (node (node (node (node (lf 1204359) (lf 10603749406) (lf 1204359) (lf 1204359)) (node (lf 1368199) (lf 10403037198) (lf 1368199) (lf 1368199)) (node (lf 44535388872717) (lf 9932832788) (lf 44535388872717) (lf 44535388872717)) (lf 130307833036972)) (node (node (lf 13490004101) (lf 15033172003) (lf 13490004101) (lf 13490004101)) (node (lf 167130062790672) (lf 13288824902) (lf 167130062790672) (lf 167130062790672)) (node (lf 102762974726248130400632852) (lf 129755526299716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443)) (node (node (lf 46731190542357) (lf 6715425577628246376478) (lf 46731190542357) (lf 46731190542357)) (node (lf 2056383) (lf 138001997414456) (lf 2056383) (lf 2056383)) (lf 6510321693) (lf 3547567)) (node (node (lf 84122707067016) (lf 116561923440716) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111747322053) (lf 107761266884616) (lf 117111747322053) (lf 117111747322053)) (lf 7852630117) (lf 89620398407696))) (node (node (node (lf 4630618117) (lf 918833290969448500) (lf 4630618117) (lf 4630618117)) (node (lf 127555161342116) (lf 1130485979774369812) (lf 127555161342116) (lf 127555161342116)) (node (lf 130306960629901) (lf 7231871356900223533078) (lf 130306960629901) (lf 130306960629901)) (lf 7852433461)) (node (node (lf 42334217707533) (lf 810742494416699408) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 792723704772952100) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232641372183) (lf 16509747288) (lf 52232641372183) (lf 52232641372183)) (lf 3408145)) (node (node (lf 117110136348821) (lf 7527082324569524437036) (lf 117110136348821) (lf 117110136348821)) (node (lf 499757) (lf 138001863344196) (lf 499757) (lf 499757)) (lf 6510338079) (lf 3359055)) (node (node (lf 10478164980977407000588) (lf 698139315229851656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035945575462789314) (lf 81373255860236) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9003074085041038983332) (lf 117653516083216))) (node (node (node (lf 1543577607) (lf 12885426211) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 1044920335634071572) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920481182422974478) (lf 135250937036836) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 17114783975)) (node (node (lf 1171471) (lf 6346382606463792283672) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 891803996086911014) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 8707755012281399296048) (lf 53332287348821) (lf 53332287348821)) (lf 3522847)) (node (node (lf 118207768879251) (lf 8265006135112823734324) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581247) (lf 1130533262130511942) (lf 1581247) (lf 1581247)) (lf 123709958095056) (lf 3473755)) (node (node (lf 855771350710796430) (lf 1130531058946473992) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933703852101) (lf 7305703363693911605260) (lf 48933703852101) (lf 48933703852101)) (lf 16040911047) (lf 954852741401444376))) (node (node (node (lf 13356032135) (lf 954875282128011340) (lf 13356032135) (lf 13356032135)) (node (lf 11879637135) (lf 137998776336406) (lf 11879637135) (lf 11879637135)) (node (lf 7718215763) (lf 127555160834096) (lf 7718215763) (lf 7718215763)) (lf 2056427)) (node (node (lf 10035244958226898321416) (lf 86871887822876) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737953558581) (lf 138000520904752) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1044949469739286608) (lf 1810635) (lf 1810635)) (lf 3424565)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (node (lf 12953567408) (lf 1062977065811017832) (lf 12953567408) (lf 12953567408)) (lf 1925351) (lf 3482023)) (node (node (lf 12148121765) (lf 85221546852364) (lf 12148121765) (lf 12148121765)) (node (lf 128106595147913) (lf 127552879132686) (lf 128106595147913) (lf 128106595147913)) (lf 1908937) (lf 954848888547205148))))) (node (node (node (node (node (lf 155653) (lf 1144000075715338268) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 85221547114508) (lf 15369281669) (lf 15369281669)) (node (lf 1044949476249747652) (lf 7674638246268285353998) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9224444023324234301610)) (node (node (lf 40133852274697) (lf 13691805772) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040386703) (lf 1130537656955863062) (lf 16040386703) (lf 16040386703)) (node (lf 14430134419) (lf 13288128568) (lf 14430134419) (lf 14430134419)) (lf 14093884494345342271550)) (node (node (lf 1543675923) (lf 100066027552796) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937314840) (lf 936845489918836784) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 2056415) (lf 3211577)) (node (node (lf 48929945346057) (lf 116561118134336) (lf 48929945346057) (lf 48929945346057)) (node (lf 680003) (lf 76974940848136) (lf 680003) (lf 680003)) (lf 1925315) (lf 3342711))) (node (node (node (lf 1597579) (lf 900827139401121836) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 137998239203342) (lf 11879637157) (lf 11879637157)) (node (lf 100344827939109294114947084) (lf 90170020102166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718443)) (node (node (lf 9597722763) (lf 17046986878) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 15570526312) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 127556637229126) (lf 990909030104334484) (lf 990909030104334484)) (lf 3547567)) (node (node (lf 117108257235091) (lf 100066161770526) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056363) (lf 138004279394360) (lf 2056363) (lf 2056363)) (lf 6241755165) (lf 3342661)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 129751499767816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6778560549) (lf 94568939094032))) (node (node (node (lf 10000343173) (lf 900819985864613942) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 1130494775867523092) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854107422429315212) (lf 91270471270436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829)) (node (node (lf 112710479093899) (lf 900819985864507408) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 90170356072484) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215052822) (lf 135256305746036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3424537)) (node (node (lf 7822230218758660702340) (lf 105564659515436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 1071964473856475204) (lf 12685058221) (lf 12685058221)) (lf 778271) (lf 3424597)) (node (node (lf 846763051944411276) (lf 747682759421771784) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1646665) (lf 9395699724) (lf 1646665) (lf 1646665)) (lf 7047274535) (lf 734172511369134104))) (node (node (node (lf 4764917767) (lf 1144019866924638272) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 1130538756333289492) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448785) (lf 114360350015526) (lf 5436448785) (lf 5436448785)) (lf 16577650871)) (node (node (lf 10671480967) (lf 98966247473176) (lf 10671480967) (lf 10671480967)) (node (lf 93696104703966975552176150) (lf 137999850078246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106505241) (lf 107758045659192) (lf 48934106505241) (lf 48934106505241)) (lf 3326245)) (node (node (lf 118207768879239) (lf 117659824472116) (lf 118207768879239) (lf 118207768879239)) (node (lf 17114325175) (lf 114359611883600) (lf 17114325175) (lf 17114325175)) (lf 15101296848) (lf 3440993)) (node (node (lf 319523) (lf 1130538755527983112) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 81373390077966) (lf 57729259970569) (lf 57729259970569)) (lf 1908841) (lf 1143997876692082712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819741998096760862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1071941932861472780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 1071934784022446094) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315693613)) (node (node (lf 9740205143287027277830) (lf 14227767363) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1071961176731369614) (lf 11141341222) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 64327135158341) (lf 15838576696) (lf 64327135158341) (lf 64327135158341)) (lf 9408965512754617893054)) (node (node (lf 12013723795) (lf 109961632350236) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 1130531061630828592) (lf 1548467) (lf 1548467)) (lf 1728667) (lf 3506491)) (node (node (lf 48932092846101) (lf 123158187999296) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (lf 1597603) (lf 3375485))) (node (node (node (lf 1089541) (lf 963864884029186092) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 85221681332238) (lf 15637815463) (lf 15637815463)) (node (lf 130305886871693) (lf 107762206408726) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691)) (node (node (lf 1155085) (lf 774702701744422928) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 15973179502) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653250196) (lf 13959364688) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260681)) (node (node (lf 86321931657349) (lf 109961766567966) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575917) (lf 138005084799032) (lf 4362575917) (lf 4362575917)) (lf 15101304989) (lf 3293511)) (node (node (lf 221195) (lf 139653010145376) (lf 221195) (lf 221195)) (node (lf 8412670172895966150788) (lf 7674737322161552801800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241445) (lf 107215269134352))) (node (node (node (lf 11074117765) (lf 1144014369366499382) (lf 11074117765) (lf 11074117765)) (node (lf 1400971) (lf 882790749048438804) (lf 1400971) (lf 1400971)) (node (lf 7449747471) (lf 108862657576996) (lf 7449747471) (lf 7449747471)) (lf 69826975031351)) (node (node (lf 112711552966797) (lf 918844280247222288) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574692) (lf 1098968479434702884) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116066455) (lf 1071946878650351652) (lf 135804116066455) (lf 135804116066455)) (lf 3473693)) (node (node (lf 30238650343447) (lf 7896125292435443646508) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592311) (lf 936857584546742342) (lf 4362592311) (lf 4362592311)) (lf 15101321375) (lf 3424599)) (node (node (lf 8117414155484147122316) (lf 882790748243132424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 9395961868) (lf 40136939708425) (lf 40136939708425)) (lf 7986798631) (lf 774708756306296856))) (node (node (node (lf 11208302727) (lf 1008916280780783688) (lf 11208302727) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 1130494776001740822) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 130853024677926) (lf 123709085556937) (lf 123709085556937)) (lf 16510779624)) (node (node (lf 26939175854089) (lf 105563317338136) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322647) (lf 1071947981182058534) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438467608) (lf 129749620555832) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260711)) (node (node (lf 118209782210711) (lf 105565330604086) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 1098992668690514000) (lf 1581121) (lf 1581121)) (lf 942183) (lf 3342691)) (node (node (lf 1400995) (lf 698140415009931276) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 91268994875406) (lf 57730333745161) (lf 57730333745161)) (lf 1621353597059760200) (lf 819744752848519196)))) (node (node (node (node (lf 1335429) (lf 954849988058832926) (lf 1335429) (lf 1335429)) (node (lf 1324114368157466630) (lf 1130484879860072462) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1053954476615417994) (lf 107762072190996) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 130307833233612)) (node (node (lf 13490004103) (lf 14362001475) (lf 13490004103) (lf 13490004103)) (node (lf 35737416605713) (lf 2056248) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 114362363281476) (lf 64327135043605) (lf 64327135043605)) (lf 794689)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 107762541953080) (lf 1564851) (lf 1564851)) (lf 1810525) (lf 3440961)) (node (node (lf 10330573028832560988168) (lf 117661166649416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115943860034904130) (lf 91268592222216) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7852597349) (lf 3539325))) (node (node (node (lf 4630585349) (lf 864790095440904244) (lf 4630585349) (lf 4630585349)) (node (lf 15637717129) (lf 1130534357884059662) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323533) (lf 127553416003606) (lf 130306155323533) (lf 130306155323533)) (lf 16309182643)) (node (node (lf 42332338626565) (lf 900805692213133328) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929043885775664726162) (lf 16510050422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 15570108504) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 117110136316053) (lf 117658348077086) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 1130512371275055172) (lf 4094074909) (lf 4094074909)) (lf 1826911) (lf 3440973)) (node (node (lf 1269899) (lf 137999849668635) (lf 1269899) (lf 1269899)) (node (lf 5839052807) (lf 8560226073697495678984) (lf 5839052807) (lf 5839052807)) (lf 16443547845) (lf 112155286855696))) (node (node (node (lf 13221798021) (lf 954868679756505152) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 1130517865612050452) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449665551) (lf 129753378816036) (lf 7449665551) (lf 7449665551)) (lf 17114783987)) (node (node (lf 918828892453707914) (lf 14362001424) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098981675319459988) (lf 137999849816102) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108003719927611542) (lf 936845484885475376) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440927)) (node (node (lf 84023517546404981246148614) (lf 123156845821996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341879) (lf 1044943975603830854) (lf 8523341879) (lf 8523341879)) (lf 1843297) (lf 3359067)) (node (node (lf 10551960982613777399830) (lf 936833943771676680) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745223) (lf 135249326424076) (lf 57730333745223) (lf 57730333745223)) (lf 15638257863) (lf 900803493190197272))) (node (node (node (lf 13355835527) (lf 1144024267454660680) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 891797948437413910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 108863462883376) (lf 123159329734856) (lf 123159329734856)) (lf 1999080)) (node (node (lf 44531361882121) (lf 117657945423896) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 1107976778201088038) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765570287955020955674) (lf 936857580050448454) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3211569)) (node (node (lf 7896026202252887867526) (lf 116560447045686) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115624304816) (lf 130852286480472) (lf 106115624304816) (lf 106115624304816)) (lf 1990885) (lf 3309929)) (node (node (lf 10773348927599370608674) (lf 738675560435449868) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 110514274869385) (lf 108861181181966) (lf 110514274869385) (lf 110514274869385)) (lf 1908967) (lf 918820090991370268)))) (node (node (node (node (lf 1335431) (lf 13087522846) (lf 1335431) (lf 1335431)) (node (lf 1892519) (lf 738675560569667598) (lf 1892519) (lf 1892519)) (node (lf 59928820162573) (lf 127553281785876) (lf 59928820162573) (lf 59928820162573)) (lf 1067481769849749676)) (node (node (lf 13490135177) (lf 15033720928) (lf 13490135177) (lf 13490135177)) (node (lf 1450157) (lf 16845946950) (lf 1450157) (lf 1450157)) (node (lf 134704470319301) (lf 134153572876356) (lf 134704470319301) (lf 134704470319301)) (lf 3326211)) (node (node (lf 46732801155093) (lf 98966650126366) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466539) (lf 114359611818040) (lf 1466539) (lf 1466539)) (lf 6241820749) (lf 3178821)) (node (node (lf 10268885140) (lf 117661435084876) (lf 10268885140) (lf 10268885140)) (node (lf 125907840344261) (lf 108860778528776) (lf 125907840344261) (lf 125907840344261)) (lf 7315693637) (lf 107212584452112))) (node (node (node (lf 2483200005) (lf 954862087988478004) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881714614408) (lf 10403086356) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8707854109071898132676) (lf 7305658333195195957270) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724904574675183108148)) (node (node (lf 42334217805837) (lf 900814488306286608) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 90170355810340) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 135255500439656) (lf 65426780905495) (lf 65426780905495)) (lf 3457297)) (node (node (lf 117110136283269) (lf 7822230229749414133804) (lf 117110136283269) (lf 117110136283269)) (node (lf 499741) (lf 1044942876092203076) (lf 499741) (lf 499741)) (lf 778327) (lf 3408207)) (node (node (lf 10478164998020038606868) (lf 1130485978969063432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 963880284776317062) (lf 82472767504396) (lf 963880284776317062) (lf 963880284776317062)) (lf 1892455) (lf 1335312))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 1130531059751780372) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407054862) (lf 96768163708966) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 17114783959)) (node (node (lf 1140973579) (lf 85772107743256) (lf 1140973579) (lf 1140973579)) (node (lf 65424767508519) (lf 1130512369261789222) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 9076734929752535203888) (lf 48934106603593) (lf 48934106603593)) (lf 3178789)) (node (node (lf 87421443301511) (lf 105565196386356) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575583) (lf 1071965573368102982) (lf 12953575583) (lf 12953575583)) (lf 123709958095056) (lf 3539291)) (node (node (lf 999903581552459926) (lf 1062934733338279944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874309) (lf 1062926485121597452) (lf 57729796874309) (lf 57729796874309)) (lf 16040911015) (lf 963859940656201752))) (node (node (node (lf 1122313) (lf 954875276826345539) (lf 1122313) (lf 1122313)) (node (lf 16040468647) (lf 1130531059885998102) (lf 16040468647) (lf 16040468647)) (node (lf 7718232147) (lf 129754184122416) (lf 7718232147) (lf 7718232147)) (lf 958573)) (node (node (lf 10035389073414974177288) (lf 6641602571436743295004) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772813337) (lf 882802294390292528) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1071984262045827160) (lf 2056413) (lf 2056413)) (lf 3359031)) (node (node (lf 13745439023113) (lf 8265042170506912530496) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953551024) (lf 1130537662458789992) (lf 12953551024) (lf 12953551024)) (lf 1990887) (lf 3195253)) (node (node (lf 11611185285) (lf 137998104985612) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035269) (lf 129751902421006) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491) (lf 963856087936163868))))) (node (node (node (node (node (lf 90119) (lf 810737553727979550) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 137998105247756) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 936826793187803150) (lf 936859236700815496) (lf 936859236700815496)) (lf 1941613)) (node (node (lf 9739988966106397196292) (lf 1144026463994478659) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 855780697633505422) (lf 1130538756467507222) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8929188018558074372242) (lf 13959299128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1148555360443678910)) (node (node (lf 10134659219) (lf 8265006121918684200988) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 96767425839152) (lf 516147) (lf 516147)) (lf 1826971) (lf 3277113)) (node (node (lf 48932092846103) (lf 9371900858127027437632) (lf 48932092846103) (lf 48932092846103)) (node (lf 1614019) (lf 9076428662987640897544) (lf 1614019) (lf 1614019)) (lf 1925283) (lf 3449251))) (node (node (node (lf 1335443) (lf 918828892922937388) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 882790748645785614) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 91269531746326) (lf 114912724082885) (lf 114912724082885)) (lf 17114718439)) (node (node (lf 13624254603) (lf 17046683715) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 16846225512) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 129755660517446) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3178761)) (node (node (lf 99516339626131) (lf 9371765731446508404766) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 138004547862584) (lf 2056347) (lf 2056347)) (lf 761885) (lf 3162439)) (node (node (lf 237595) (lf 139652204838996) (lf 237595) (lf 237595)) (node (lf 7822338331541218279556) (lf 135249057988616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906709733) (lf 94562496643088))) (node (node (node (lf 11074084997) (lf 900827140072210486) (lf 11074084997) (lf 11074084997)) (node (lf 1417387) (lf 792718756500865044) (lf 1417387) (lf 1417387)) (node (lf 8707854109071898083468) (lf 96768029491236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443416757)) (node (node (lf 95118293049477) (lf 12214255632) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859460757) (lf 1044925283906158628) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 7305703376888051138596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3375389)) (node (node (lf 7822230220957683957892) (lf 7527172396562072010796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 1098986071620747332) (lf 12685058205) (lf 12685058205)) (lf 8523603999) (lf 3539285)) (node (node (lf 990878240020267148) (lf 1130494775062216712) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 107761535320076) (lf 44535120453701) (lf 44535120453701)) (lf 7449927751) (lf 702645109250031640))) (node (node (node (lf 4765048839) (lf 918844280247222339) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 10403102742) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 11140792358) (lf 6510223433) (lf 6510223433)) (lf 140204310192311)) (node (node (lf 86871016292486) (lf 7896026202248525037592) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407757334) (lf 1044926383417786406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332377) (lf 936857579513495608) (lf 53332287332377) (lf 53332287332377)) (lf 3162407)) (node (node (lf 118209782161559) (lf 123157382692916) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564831) (lf 138002668650576) (lf 1564831) (lf 1564831)) (lf 843877) (lf 3514795)) (node (node (lf 352291) (lf 698136016963354636) (lf 352291) (lf 352291)) (node (lf 57730333810761) (lf 82472901722126) (lf 57730333810761) (lf 57730333810761)) (lf 1621353597059760200) (lf 711654507528044572)))) (node (node (node (node (lf 1106053) (lf 864780749256523806) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1130537656284774412) (lf 1368103) (lf 1368103)) (node (lf 630859) (lf 82473304375316) (lf 630859) (lf 630859)) (lf 7315497005)) (node (node (lf 9740205143287027277828) (lf 14228676692) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1071961176731336846) (lf 16845684774) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 64327403610181) (lf 16375513144) (lf 64327403610181) (lf 64327403610181)) (lf 1040481)) (node (node (lf 14161207443) (lf 112160655638556) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 1062946279485440048) (lf 1548459) (lf 1548459)) (lf 2056395) (lf 3350935)) (node (node (lf 48932092846089) (lf 139650862661696) (lf 48932092846089) (lf 48932092846089)) (node (lf 1613893) (lf 7305586267904576503816) (lf 1613893) (lf 1613893)) (lf 8929278100447367282850) (lf 3391869))) (node (node (node (lf 872488965) (lf 11544059948) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 137998239465486) (lf 15637733513) (lf 15637733513)) (node (lf 130306155323589) (lf 108861718052886) (lf 130306155323589) (lf 130306155323589)) (lf 16443662515)) (node (node (lf 42332338626571) (lf 900803493189845008) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308936883) (lf 16375832692) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 127557308317776) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 99516339658901) (lf 112160789856286) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575901) (lf 135250333057080) (lf 4362575901) (lf 4362575901)) (lf 14832804045) (lf 3457353)) (node (node (lf 1286299) (lf 137998641618964) (lf 1286299) (lf 1286299)) (node (lf 1630279) (lf 891787498916200456) (lf 1630279) (lf 1630279)) (lf 16443613413) (lf 109962102112272))) (node (node (node (lf 13221601413) (lf 900825489529700416) (lf 13221601413) (lf 13221601413)) (node (lf 1925291) (lf 891797948303196180) (lf 1925291) (lf 1925291)) (node (lf 7449698375) (lf 114360215797796) (lf 7449698375) (lf 7449698375)) (lf 13798732086116386258998)) (node (node (lf 774704907278172292) (lf 1008918473160097808) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098981675319574676) (lf 1107975678689460260) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553951430) (lf 7674638259462424887334) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522845)) (node (node (lf 47830836387863) (lf 112161729380396) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592287) (lf 1130517868967493702) (lf 4362592287) (lf 4362592287)) (lf 17114587351) (lf 3473751)) (node (node (lf 1302559) (lf 1130511267736879112) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 127552744914956) (lf 48933703852103) (lf 48933703852103)) (lf 6912794663) (lf 810737553325326360))) (node (node (node (lf 13355786375) (lf 13423108168) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 85222217941014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027423944) (lf 135251071254566) (lf 14027423944) (lf 14027423944)) (lf 2015476)) (node (node (lf 44531361898505) (lf 112160387203096) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 1130534359494672422) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210304249880) (lf 130849266401336) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309863)) (node (node (lf 6715326495144419672198) (lf 7896107283534492270646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543153) (lf 127553751547992) (lf 4362543153) (lf 4362543153)) (lf 106994141370981130044981282) (lf 3178857)) (node (node (lf 1466531) (lf 1130485979237498892) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 96766553096206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 197919140266056) (lf 900805692213452828)))) (node (node (node (node (lf 1597573) (lf 963857187447791646) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 698140415144149006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 108861583835156) (lf 1679437) (lf 1679437)) (lf 130307833233580)) (node (node (lf 10268778629) (lf 14362894422) (lf 10268778629) (lf 10268778629)) (node (lf 167130062790700) (lf 13154607172) (lf 167130062790700) (lf 167130062790700)) (node (lf 102762974726248130400632900) (lf 13154058308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3162371)) (node (node (lf 15944596496403) (lf 139648446742556) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564843) (lf 138001863180344) (lf 1564843) (lf 1564843)) (lf 6510321741) (lf 3473729)) (node (node (lf 10330573028832560971784) (lf 123158724870216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926681079912863791333380) (lf 96766150443016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258181) (lf 3359103))) (node (node (node (lf 1409392645) (lf 900818886352986164) (lf 1409392645) (lf 1409392645)) (node (lf 15637815433) (lf 1107970730014720014) (lf 15637815433) (lf 15637815433)) (node (lf 121509793800333) (lf 134150485868566) (lf 121509793800333) (lf 121509793800333)) (lf 9224480056519836713138)) (node (node (lf 24740957921293) (lf 10469212176) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 16846340214) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 15838576728) (lf 65426915254295) (lf 65426915254295)) (lf 3293453)) (node (node (lf 99516339626117) (lf 123155906297886) (lf 99516339626117) (lf 99516339626117)) (node (lf 499765) (lf 936856485035114564) (lf 499765) (lf 499765)) (lf 6510338135) (lf 3457357)) (node (node (lf 1286173) (lf 138005084799003) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 1044909887320686600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443547813) (lf 112163272884240))) (node (node (node (lf 1105927) (lf 1008911880586788928) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 85222083985428) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879407054918) (lf 130852890460196) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577880279)) (node (node (lf 7527046286980775231620) (lf 15033171984) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 882796796832153638) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1062946276330897456) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3473695)) (node (node (lf 87421443301523) (lf 139649520484396) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341855) (lf 1130531063107223622) (lf 8523341855) (lf 8523341855)) (lf 6510288977) (lf 3391835)) (node (node (lf 10551960982613777399822) (lf 85221278679048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933166964745) (lf 7305649320498383061004) (lf 48933166964745) (lf 48933166964745)) (lf 15638257831) (lf 918823944382414872))) (node (node (node (lf 11208417415) (lf 1144024264971190339) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 1130512368188047382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 114361021104176) (lf 1728595) (lf 1728595)) (lf 2089211)) (node (node (lf 44533509398541) (lf 123155503644696) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107986125593821334) (lf 1130538757541249062) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827037) (lf 8560226107782356140102) (lf 1827037) (lf 1827037)) (lf 3244337)) (node (node (lf 7896026205551489900678) (lf 117659958689846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953567420) (lf 134150821412952) (lf 12953567420) (lf 12953567420)) (lf 1876163) (lf 3342697)) (node (node (lf 10773348923200854310916) (lf 1130494775330652172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035271) (lf 114358739402766) (lf 128107132035271) (lf 128107132035271)) (lf 15638241481) (lf 918841536836894748)))) (node (node (node (node (lf 1597575) (lf 1144003926154002462) (lf 1597575) (lf 1597575)) (node (lf 12282290311) (lf 1130494775464869902) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 129752305074196) (lf 59928551661581) (lf 59928551661581)) (lf 130307430383788)) (node (node (lf 900803497552822404) (lf 15033172035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953460909) (lf 13959913552) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206597) (lf 135253084520516) (lf 134705007206597) (lf 134705007206597)) (lf 3350935)) (node (node (lf 46732801187861) (lf 7084369466302363254814) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466523) (lf 10402594872) (lf 1466523) (lf 1466523)) (lf 761941) (lf 3195205)) (node (node (lf 84122707067016) (lf 123158993305676) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907571875973) (lf 114358336749576) (lf 125907571875973) (lf 125907571875973)) (lf 7315693605) (lf 85766403489808))) (node (node (node (lf 4630683653) (lf 963869282075697204) (lf 4630683653) (lf 4630683653)) (node (lf 127554490237064) (lf 16845537300) (lf 127554490237064) (lf 127554490237064)) (node (lf 8117504253868195217548) (lf 891795194289520662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662549)) (node (node (lf 80999653353768227677749252) (lf 918828887084204048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987297813) (lf 882795697320525860) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 134156257230956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953559221) (lf 1130531062973005892) (lf 12953559221) (lf 12953559221)) (lf 8523604055) (lf 3457359)) (node (node (lf 10478164998020038606860) (lf 10402988040) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1035937878814244998) (lf 90169349013516) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449944167) (lf 548880))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 1071941933398343700) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879407022094) (lf 11140530214) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 17114783927)) (node (node (lf 1140973575) (lf 8264852997332330070040) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508503) (lf 936839992360697894) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 1071953475720118320) (lf 48934106603545) (lf 48934106603545)) (lf 3195173)) (node (node (lf 100615985504407) (lf 109963242962996) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114341567) (lf 1130534361642156102) (lf 17114341567) (lf 17114341567)) (lf 15101313244) (lf 3318163)) (node (node (lf 999903581552459918) (lf 1130533257969762312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120437257) (lf 8707754992490189996044) (lf 44535120437257) (lf 44535120437257)) (lf 16577781959) (lf 10939990040))) (node (node (node (lf 13745036271623) (lf 963882476215304259) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040468623) (lf 1130533258909286422) (lf 16040468623) (lf 16040468623)) (node (lf 5839151123) (lf 130853695766576) (lf 5839151123) (lf 5839151123)) (lf 1711431637323710524)) (node (node (lf 10035389090457605750796) (lf 7527046286976412385308) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737953558553) (lf 1130511270421233712) (lf 35737953558553) (lf 35737953558553)) (lf 1810587) (lf 3424567)) (node (node (lf 31337759301653) (lf 109964048269376) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 1130538761970434152) (lf 565315) (lf 565315)) (lf 1892547) (lf 3162487)) (node (node (lf 15369347237) (lf 882790748511567884) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 130851414065166) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235) (lf 10940022812))))) (node (node (node (node (node (lf 286727) (lf 810734798842003486) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 1044920335097200652) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044945627757707400) (lf 78071231610894) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315742797)) (node (node (lf 9740205138888510980100) (lf 963886874261880899) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176731369638) (lf 11007123492) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1744981) (lf 720952) (lf 1744981) (lf 1744981)) (lf 1148555360443547838)) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455200006170) (lf 138000521166896) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1728715) (lf 3359035)) (node (node (lf 31337759285257) (lf 8265105220901695832128) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 81372987424776) (lf 1630403) (lf 1630403)) (lf 1990851) (lf 3187075))) (node (node (node (lf 1597587) (lf 918841537910636588) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 891797947900542990) (lf 15637733541) (lf 15637733541)) (node (lf 114912724082829) (lf 96767089967126) (lf 114912724082829) (lf 114912724082829)) (lf 139654017663206)) (node (node (lf 13624270987) (lf 17047249022) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 15838961772) (lf 3691405331) (lf 3691405331)) (node (lf 1098995421161226388) (lf 134153707094086) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211529)) (node (node (lf 117108525670547) (lf 8265006123018195828766) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150015983770) (lf 130852286480440) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15101305045) (lf 3211591)) (node (node (lf 253979) (lf 123159664394326) (lf 253979) (lf 253979)) (node (lf 8412634141899923931268) (lf 7305658325498614562824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443580645) (lf 107213926793232))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 85222083723284) (lf 11611234443) (lf 11611234443)) (node (lf 7449747527) (lf 11006312484) (lf 7449747527) (lf 7449747527)) (lf 1103514964915290292)) (node (node (lf 112710479093893) (lf 12885426192) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 1062939682415673380) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 90165859516452) (lf 135804653068487) (lf 135804653068487)) (lf 3391773)) (node (node (lf 7822230220957885309060) (lf 109962706092076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992669) (lf 1107993270875504708) (lf 12684992669) (lf 12684992669)) (lf 15101321431) (lf 3359063)) (node (node (lf 990895282651873428) (lf 1130500272620437512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166964805) (lf 108861046964236) (lf 48933166964805) (lf 48933166964805)) (lf 7449927719) (lf 734173610880778264))) (node (node (node (lf 9597689991) (lf 954873085252239432) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 738675561106538518) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416017) (lf 127554489745446) (lf 5436416017) (lf 5436416017)) (lf 9372058511608756486326)) (node (node (lf 9346855575561) (lf 100065759117336) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730988573316399126) (lf 1130531060959739942) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972287513) (lf 108857557303352) (lf 48933972287513) (lf 48933972287513)) (lf 3211559)) (node (node (lf 100615985488019) (lf 139650057355316) (lf 100615985488019) (lf 100615985488019)) (node (lf 2089151) (lf 1044949473161969744) (lf 2089151) (lf 2089151)) (lf 942181) (lf 3195235)) (node (node (lf 1351843) (lf 698139315498287116) (lf 1351843) (lf 1351843)) (node (lf 48933703852041) (lf 675618015336906766) (lf 48933703852041) (lf 48933703852041)) (lf 197919140266084) (lf 878296495806578716)))) (node (node (node (node (lf 1138821) (lf 900806791725080606) (lf 1138821) (lf 1138821)) (node (lf 1324087979878400006) (lf 1130538755796418572) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15772262603) (lf 91269397528596) (lf 15772262603) (lf 15772262603)) (lf 130307900154029)) (node (node (lf 10268778631) (lf 1144030862041055299) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176328683662) (lf 11812429872) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 48933972254741) (lf 16509747256) (lf 48933972254741) (lf 48933972254741)) (lf 1040449)) (node (node (lf 14161436819) (lf 116558702215196) (lf 14161436819) (lf 14161436819)) (node (lf 1548443) (lf 1071953478740197424) (lf 1548443) (lf 1548443)) (lf 1663131) (lf 3375425)) (node (node (lf 10330428896601853558792) (lf 112163608428616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 55531042086981) (lf 675614716802023432) (lf 55531042086981) (lf 55531042086981)) (lf 1876069) (lf 3416479))) (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 1044920335231418382) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 114359276273686) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275)) (node (node (lf 42333143932939) (lf 10200743952) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282388627) (lf 16846323828) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 129756331606096) (lf 52232775721031) (lf 52232775721031)) (lf 3326217)) (node (node (lf 117108525703317) (lf 116558836432926) (lf 117108525703317) (lf 117108525703317)) (node (lf 532541) (lf 138005219033144) (lf 532541) (lf 532541)) (lf 14832803997) (lf 3375437)) (node (node (lf 1302683) (lf 137998775836694) (lf 1302683) (lf 1302683)) (node (lf 5839069255) (lf 8560181037701221892104) (lf 5839069255) (lf 5839069255)) (lf 15906676933) (lf 109955995164688))) (node (node (node (lf 11074183301) (lf 900827140743299136) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1130512368053829652) (lf 1417261) (lf 1417261)) (node (lf 5033746447) (lf 11006574628) (lf 5033746447) (lf 5033746447)) (lf 13798700558169410289718)) (node (node (lf 918820095354028164) (lf 13690830864) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098977826827436180) (lf 792724804284579878) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999917328870719638) (lf 91265371144230) (lf 999917328870719638) (lf 999917328870719638)) (lf 3359007)) (node (node (lf 47832447000599) (lf 116559775957036) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523358271) (lf 108862053744710) (lf 8523358271) (lf 8523358271)) (lf 14967038111) (lf 3490135)) (node (node (lf 10551816850382935736334) (lf 891797947497889800) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874311) (lf 129751768203276) (lf 57729796874311) (lf 57729796874311)) (lf 16040927463) (lf 819744752580083736))) (node (node (node (lf 10134610055) (lf 13422362691) (lf 10134610055) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 137998776074262) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15034097868) (lf 11811618864) (lf 15034097868) (lf 15034097868)) (lf 16510779624)) (node (node (lf 44533509398543) (lf 116558433779736) (lf 44533509398543) (lf 44533509398543)) (node (lf 855784546461073558) (lf 1098969578946330662) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778315) (lf 891820484265033796) (lf 778315) (lf 778315)) (lf 3326247)) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11806208975238779568176) (lf 138004279394392) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1892581) (lf 3211625)) (node (node (lf 1351717) (lf 10403020812) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 9529917454) (lf 114912455614661) (lf 114912455614661)) (lf 197919140249672) (lf 900827138327379996)))) (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (node (lf 1499303) (lf 1130485979371716622) (lf 1499303) (lf 1499303)) (node (lf 59928820162629) (lf 114359142055956) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676)) (node (node (lf 110511187370117) (lf 1144031961552699459) (lf 110511187370117) (lf 110511187370117)) (node (lf 167129056116752) (lf 16845930564) (lf 167129056116752) (lf 167129056116752)) (node (lf 102762089264516544363790356) (lf 127556503011396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3285391)) (node (node (lf 29139004497941) (lf 94568603549726) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564827) (lf 108862053597240) (lf 1564827) (lf 1564827)) (lf 794717) (lf 3522881)) (node (node (lf 84122774184073) (lf 139651399532616) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115941660810297348) (lf 9127264264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047258149) (lf 3383707))) (node (node (node (lf 2483134469) (lf 900827139937992756) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 698140415546802196) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886822541) (lf 135249997512726) (lf 130305886822541) (lf 130305886822541)) (lf 2007157)) (node (node (lf 42333143965709) (lf 10603446288) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 747687708499165220) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 16375513176) (lf 47834326425623) (lf 47834326425623)) (lf 3375377)) (node (node (lf 117108525670533) (lf 139648580960286) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 107762542116932) (lf 4094009373) (lf 4094009373)) (lf 794719) (lf 3539277)) (node (node (lf 10478020865789331144716) (lf 698134917183275016) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 118210990497927) (lf 1107960283043397640) (lf 118210990497927) (lf 118210990497927)) (lf 15369543845) (lf 116553870237712))) (node (node (node (lf 1006706695) (lf 1008913531800387648) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 137998642118676) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322848423588385046542) (lf 134151425392676) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880247)) (node (node (lf 918828892453707908) (lf 17046683664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638441930791) (lf 1130511269750145062) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1098975073886732336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490079)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953575607) (lf 1062958374113345606) (lf 12953575607) (lf 12953575607)) (lf 12986944728738600517712) (lf 3440987)) (node (node (lf 86441664369572064459407374) (lf 137997836812296) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259986953) (lf 792710503989641228) (lf 57729259986953) (lf 57729259986953)) (lf 16577847527) (lf 918817891968114712))) (node (node (node (lf 13355901063) (lf 1144024269602144328) (lf 13355901063) (lf 13355901063)) (node (lf 16040468651) (lf 1130517865746268182) (lf 16040468651) (lf 16040468651)) (node (lf 5839167571) (lf 11811881008) (lf 5839167571) (lf 5839167571)) (lf 2056435)) (node (node (lf 44533509398537) (lf 139648178307096) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974220062870) (lf 96767425577008) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810643) (lf 1044943972181147718) (lf 1810643) (lf 1810643)) (lf 3391797)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115624304816) (lf 138005219033176) (lf 106115624304816) (lf 106115624304816)) (lf 1876131) (lf 3285391)) (node (node (lf 10773348927598900822020) (lf 792718755963994124) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455614601) (lf 9530179598) (lf 114912455614601) (lf 114912455614601)) (lf 1908965) (lf 954852741669879836)))) (node (node (node (node (lf 1204363) (lf 1144001175226966046) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 792718756098211854) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947140) (lf 134150351650836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999)) (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (node (lf 1581233) (lf 1269848) (lf 1581233) (lf 1581233)) (node (lf 134704470204565) (lf 114362497499206) (lf 134704470204565) (lf 134704470204565)) (lf 3449251)) (node (node (lf 86321931657363) (lf 7896026205547059920926) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056371) (lf 16845045816) (lf 2056371) (lf 2056371)) (lf 6241820701) (lf 3227973)) (node (node (lf 10268885128) (lf 139651667968076) (lf 10268885128) (lf 10268885128)) (node (lf 125908377247941) (lf 9127526408) (lf 125908377247941) (lf 125908377247941)) (lf 7852564549) (lf 107212852920336))) (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (node (lf 127555161342088) (lf 738675560972320788) (lf 127555161342088) (lf 127555161342088)) (node (lf 8707800064226900869260) (lf 882787996242837526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662517)) (node (node (lf 81000834017446539126980612) (lf 11543085072) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 891802896575283236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 135255768875116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3277079)) (node (node (lf 7822122132367603810436) (lf 9371756731943835041836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559213) (lf 1062957274601717828) (lf 12953559213) (lf 12953559213)) (lf 6376054815) (lf 3375445)) (node (node (lf 85837127663780156267462668) (lf 16845438984) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 91268860657676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986815079) (lf 1597456))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 1130534358286712852) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 107763280150566) (lf 1712209) (lf 1712209)) (lf 16577781975)) (node (node (lf 2080514063) (lf 86871619387416) (lf 2080514063) (lf 2080514063)) (node (lf 65424633159703) (lf 1130517866820010022) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 891820483057057848) (lf 53332287348809) (lf 53332287348809)) (lf 3227941)) (node (node (lf 118208171548823) (lf 112162266251316) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564855) (lf 1098987171132375110) (lf 1564855) (lf 1564855)) (lf 123709958095056) (lf 3375457)) (node (node (lf 8191210140077751713934) (lf 1071941932593037320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745221) (lf 1062926485121859596) (lf 57730333745221) (lf 57730333745221)) (lf 16577781927) (lf 10201096216))) (node (node (node (lf 40133315338247) (lf 13691543628) (lf 40133315338247) (lf 40133315338247)) (node (lf 16040419471) (lf 1071941933532561430) (lf 16040419471) (lf 16040419471)) (node (lf 14430150867) (lf 135251742343216) (lf 14430150867) (lf 14430150867)) (lf 2089087)) (node (node (lf 10035389090457605750792) (lf 94568469331996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953542169) (lf 891809493645049904) (lf 35737953542169) (lf 35737953542169)) (lf 1827027) (lf 3506487)) (node (node (lf 48929945346069) (lf 112163071557696) (lf 48929945346069) (lf 48929945346069)) (node (lf 581699) (lf 1130537662727225452) (lf 581699) (lf 581699)) (lf 1892515) (lf 3252619)) (node (node (lf 12148056197) (lf 891797947766325260) (lf 12148056197) (lf 12148056197)) (node (lf 128106595131529) (lf 135249460641806) (lf 128106595131529) (lf 128106595131529)) (lf 15906726091) (lf 10469531676))))))
set_option maxRecDepth 524288 in
private def p24011 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3836008800d02d9382e006816e9c13078c1098dc30111381e2e1806104290ee61c383b88207078c081817d05b208540a986eb0d7f1ddc35f4e0580e60ef2169c65b0cba05c2167c2d306160b3a701c5470ab53806097852f094937de2358df69bff13ec27a83630d0d37f60ba8c110312321a0bac187031a30620b8c175003205c224ec65d093937ee6fd8c19190e05f46184dfb9bf630440c28c0c9bf7062c0bf8c289bf3041409e4df78a4e156a30ec01f018634a230cc61d0ae218626fac1c5020a34a26f9c46311d937c62e085ea9bdf16dc1054ded814603326f5c35f05dd37a62c480289bcf04140b74de58e1a1dd26f1c463133907d60f0803704b607d26f0c10502851b8e2f581e104b600dc3714ddf81460342086c1af021a14426edc1271bb537761c285270a520eaa2b1c2a106f115862b184f50ac11bf63c286fc9bb714bc68041c9835a07226ecc54b0ab5375e05180ce9bab06cc0d680ce8ef71e243bd4dd3814603926e8c1eb048e00a26e7c2db042937361ac83709b97006c2c64dc986fe01941da4dc7861e0c841354dc583d2176c2c64dc38e2e1a925c2c0f501ee2e126e0c0870dbb1b743bfc7890d4d1bd63bf86f49b7f17a41098dbd8e2e1db26ddc7250f0e1a926dcc019003e03923a1c7850e8536de02383a88c5f163433b862f0a2136d61be83949b471e1c3924d7f83c207d26bec0690139348e1be859507b60e5263ec2b70b2e00ec0fb4c798b2a0f7c2f54c6b86021b943c3870098cf041409f4c6386ca076a28ac40d0a2a108206bc55106d21a22069c0d3001e035a612c3611a452ff6296839908792fe633a854d0cca1a1a5f9c1a706a2052c0e941db835e076a5f8c54917db19d41ae868897d713043a8c69f0da5077627e84f503b90dee4c581478d1e26aa0a0c1410022051a1bcc37b06120de2361c60108251a5e052842701a10f0603b83c08c6b19d4329868709fe18d2345c7850d850f061c384cb0bba0f02275c3670d1501fe2d483a2800f016c02e805701e2001c5f9407d8b2e07d2003c0f100b2016c02b8c25000e03c402d805700fa01fc5f5827d18d501fe13d827917f901f65f68c5b050631f2003c0f101e6016c02b800718ea2fd413c8c62800f016c02b805518f2001c03e8d9918cd01f613c822b17f1001e63c838701e201f403f805b00ae01540038d7f18ca35f41f78da3077631a425685910bde1dc434b875109d6154c238400784f2178402a8d8b07de2fc4003822317d131e6078805b00aa316c2f08d8b07de31e4638449d86c61a1224dc49b093a14426c9c5bd0bd9002600480011b2536ce15883269b6319143374daf85520bc26d6cd9d0e0536ae00f816e9b531e1c3b64d9b8d2e1d44274468b8cea1a2a382c7770e0930965f28c2504f2309a5f9cbf318e609e46304d7f80aa31946cc8c67070e35fc63585d90782132c6cd85bf18d935fe02a8d9918ce16f41c38d9b078215bc2bc85dd18da35fc20a841d000e31a462182610c2d366e02a8d9918ce165425684cb1b3631b263cc5e1070e03c403e807f00ae01545f682831b320f0463e8c79095a132c2ca85bd18ee31fc6cdcd7f082a366c2f54da7870a079c02980289b2336442744da587e2365a6d1c42d08d928ce6d085ea946328cc51885109b4336743b74d9f8b6e014c1d347218eba1c826cec7890db9366e3b8869708de1d442a984ea9b330fd46cbc5d31b15365608383269ac3013c1638142800f16f42ca8007000235842f580b90dc71dd40fa869d8d3a1b8a054c1b30151364e2ca85eb1aa60e5a6c8c7711b1f1ddc3a840a7814e03926c6c3870775362e1c383bc9b1317841434d7b870e35ea6c3cd51143d35ce0fd80288d9f35cc3674d8588ae360e35086d49b0317f43134d7f8b7e355a6becbf118e209e462f4d7b8bc20ef26bcc10502d935de235855a9a0f14ac6834d75868e071a39cc7391ae71e5c3af4d71826e049c01441c78a5e071a6b7c52d094535b62ee8d6b870e0f026b4c3870bc20f026b3c34106ed359619f83749ac711fc254471f8e3e1ace3bf86b29ac316f46ab4d5f835a357a3b2c7970e711d3e3c4871c8e8f1e5c3a3473d8d8e1d82350c6a10e791a7e34f874a8dff1d3c3b286fe9abf0d040e44d5d8e421d743704d098a6234226adc6f90f0a1b226acc5f90ce11a1633a86849aaf00240008595072a35562f58d538e3a1e243b74d51835e06cc0724d4f8bfa18526a6c245050d352e122861103fa09b26a4c57b0b02189a6a3c56f0ae2189a6a2c0c70391350e0f581ed064d350612282709a7f1b943c3871a9a4f0d2c6934d3d8d421aec07e4d3b8e221b1e3c786c69a7307e41a1826a9a6f038c0ee410d821a076a37bc78f0ded1ec61c4838b0a211eb63d887ad005134d623b84c09a670aa4698c24506860c9a697c1a50a4a06ea696c3451a5704b46804d29839207141a281429a4f0a941704d2582660682691c1af02ba076a690c5b30751347e36d87178f0e1b92351c6a30e2d34760478d1b82c2067a68cc1050051345e0d781dc9a2b11fc252478d8f1e1e32689c70f1a231e5c36746d78eca1b5a3cac7970f29343e18582f09a1b0cf41b84d0b868609b2684c1ad0196341e1a381c89a0b069405a81bd1a0703f435cc6c70f1e1ae20e3c1ad025e071a680c1ad038d33fe0d38539069a074a67ec09b0341) (q (ReplayFast.packedGroup 6 0x1c926dec5c31b79111602d8e6a887f10fc27c84449d8f17340328ec58e2e084a761c76f0e9e118c6914e6980c639a2760c24d0b193afe24f83aa9d7b15e43094ebb86b60dda75cc64509411c7e2cd80a10072096405f871f1b693ade25081429ce3105c6914c5598aa2fa26a4cd490ccd31567388c5517d138ee0308e3a98ab01b4626844b1ad6176462a4eb58bb235aa759c527094536f66de8e8e91cb061416e84b511c93ac63a78eaf8ede17b2756c3691d57154468b4ea985aa0852753c7730bd93a962ca82149d471d3c3b78c789d0300e47404ea18b3e0e5a74fc0470b520e9a74ec3411a01308e6118c4a9d3723140a888d28bdf14c40e245ed8bde15942f64e719ce23132611cc4f0966308a0a9c49f02a53a660368d8c9d2f15440ef4411882202a2560cabf1582144274ac6990dd93a4e20c8db49b7b36f47464e919d1a165401e876f0e9e0e5a747c05f1cc93a362ca85e89c3f387c7124d0f9a1e0dca740c4191a4539d6339862b0ce139c62248c4a9c9b152c68b4e49883200e42ca8d551a4538fe29581c49c5f14a42af4e1789fe129270ac5910bcd0efe2e983be9c1f019c6c54e098b86383a6fac05b1c11352e1eb8e149a8b06b46fa4d29835a34a2682c3371a0934de2e18dbe872b0df41ca4d278b8639d23cbc1af1ce11e3e02d8e4c8f13019471f4787870a3a323c2c3d31cb51e0602b8e648ef30b6c717477780b6084a2b4c0610ad11dae1bf8e168ed30194724407d83c201f228ac4610a2906ee0d281ba839f069c0e741d5834e07523aec5311a8907ce0f081f283e307840f841f783c207da0dec1a5037906fe0d281be836f06940db41b9834a06e21c9c37d07251d6e17c8d2683af069c0eb41d3834e074a0e8c1a703a1083e0f1820e876b0dfc1da421183c608423acc3651a6d1c6614d8d4a8e1b0f7c74046d98e321b62366c7190d99090e38682428d371c3434d46af8e1a1aba34cc75d0d311cae3ae872a8d6b1d7435a47358ef21cd2396c7790e591aee3bc86ba8df31e1437c46f18f1e1bc234ac78f0d291cc63c787308e131e5c38446fb8f2e1bea3abc7770f011ac63c486b080171e1c005456d8ed615b23aac7690ad913ce3ad84f28ea71d5c279470b8eb213ca384c75309e51bc63aa84f2860f1c2c18346958e120c1a121c6f10485002e34a800a8d331a64005469b8d36002a71ec1ad1c7937662958dd89c4b019471242f7870e0bda718c3d51c6138161c38e049bdf079c6f741f58b3a07d2361c3890d8501fe1c2807e9a0f06b4683411183620442343c6750d0d1a2633a868888270e2420941c3835a070a0e2c1ad0389072e0d681ca8417079c10543a5870a0e921d5c3850755180e33c8602877f0e1c1df42b383da0aca242c38b0909077e0d781de83b306bc0ec43a7870a0e9a1d1c3850745394e2ee8e5297f30d8c5fc40d78cea035a6cfc3851b3d3a3621783a69d170c6c18a82f09d1311fc2664e7782aa00a213ac3df1ced08562e181e31ce60852137c26f061a09d2743c11303353a161f98d8a9d0701b46b54d2187be34821ddc387095a0eea740c03d1a4139fe00f80cc9cfb01b473dc5d91b1536a62fe86128dcb17043728da91be110d62d784349a670d7c6994725856a050a377c70d0ddd1b960f1837f0dca1c9410a83b505aa12b40b94395807202e41ca4dbf83c636fa2f2c5930bc939e62a684ea9cef00f463c8d531a411d2e279874b098139d66e78e739b7a17aa738c36503b11876298861c8e831e3c3a04d2186fa16546904e6986fe39a26b4c0791ad10e5e1be83969cdf078c10a4e3b83c6170c71d4e6d81ce021a735c02f03120222734c4b30769399e279874b8e961e143ab4e658b86084a731c0731ad539862ca8e5f8b7a17a272ec0f1010d396e2c98df09cb3354c6f84de58d5e37942f44e579bca1aba72ac5d30786362a729c38700ee132c1df410380c2040a728c52d0949393e2e983bd870e01b41de4e2f80b6172c7174e4d85b631ac6e747078f2e1c1c183427784ee0c9a109c1e3042538fe2598e3e9c9716940464e3f86fe173471f8e4985b23892723c043013939162fc809c9c870e1c2e983f9077938be6e786290c9e38bc37744ab8cc60bd2253c4a709ee12aa2e4c0650b91390633184d287530e141d44e3f9c3e0ed271ec52f03891af63c386bc8ad315a42b28e3b85b2085221ac385009a10d22e4c5c91c3e373e0f18dce9c7315f42bf80289b5736ac0724e1f9c3e1caa21ac437074d10a621a84290a211c763c4871d1b6d38de0b2819e9c6b189c719c6530b1938c602e85c89c5f1c343c147678f121d9c2b6477d8f0e1df2716c1e300b6373e2e58dce811b17f430b408b811600040464e2b86fa00cc1cb4e298d8e1b423bfc24d064d19463bf871c8c9b19442b5864c9c4f00cc6db4e2583c6173410a4e238092319a2e4c37f0b9212c41da4e2186d215440ed47758eea1bba70fc75d0dd938762c885ea9c37368c3b64db786fa167c246839689ab0e1c1f98db689a7134c27f84d49af701e46bd4e1988fe1342690c48f072d054e1c28d20800701640a980030111381e16f8e068eeb1c343ba85e69c2f172425d83b49c2b37c402e8e138ee61ab604483138eba1ab217bc5dd00da0efa17ac2f506260bda708c0411bbd31f60f08c7c9c0f078c7034e0f83c60b6c10a8dbd0bd9) (ReplayFast.packedGroup 6 0x6cc4fb8b3f1b4e013c0ff84431fe623f420e8b1315aa292c0c3805b010a1a9438b8dcf0cd22d1a47ec1ad11fa24e427e850b1ff2047425189489ff3292c2fc894507c229527f9c4fd0a1e110c0d6850b09523fcc49c88fd1292298631c811d14c13fce20e8b13168a292c15d893c967f01ec11b49f7958e089c1418ff301e209643f3802b14362cfc05089f70d4e1ac405f841d157a0fec7fb49f7805627dc7af4ff7882a11b27f9c22715751c7e20e871e967f0c3c19082710a1e13f42208c4d083622f2586cd9d0de52b3e5678053008e2702567c9cb008a2af2563c321062e35441454a09830e2aea4fbc18d1585209e07482968feb1fd47f98a088feb095412c8ac68fcf0c3c19082710a1e06c427e81b30fce2c344fb87f51572209c2218385005207a42bf8acf167e07d457f8b799d8e1b6a413cab904b606c40d98b79083610745818afb070a00a40f48577074e0ff41fd823a8feb27dc586830f064209c428781b1035a13f40d981e71b4e00a42218afb083a209c3fa80b50f691f9e187832104e21f9c7facd511e670c8418b828496f306c40d98825104e00a25abcb570836105c4fe4b579402107459a4b3f9b160fcc1f8823a93b73b1436d47e78a1e06c427e81b303d200a41c2838708863fd45048b3f16ae00e43f38ac7044a089c4ed8b7901e20f8c02e85c11e651f9e0d68255104e1f9c05b87a69feb3fd412b882e9feb0e1c1c28ff504b220ba7fac1b1035a27f44ff89f30b36089411389f9136e281c01983e300ba17042f4876f0ee61d3c18983970112121c0bc8187027e279a7f9c25713e527960d981af1ebe03944f24ff1829a07427f7c0bb03793fb61c58387099d3fae2a7866302d61342389c6fd0e25180633c86010a213fa60f581e905093f9e1638fd89fcb0d842a7816b03b53f8e28c8fda9fc3115c7efc6a10e99057e2a7815f03b53f762d981530752031c0e54fdb866e02d40de4fd98b6a082a7ebc367051b196c2a6868685130a3418a82889fab04bc71e4fbf868a3efa7e9c4770e113f4610b82f49f9f04bc2514fcd82c6067a7e5c5491f930d9c3444d2d8a5634b27e3c35d1f793f1631c82c09f873eac2b0852908d93f061ac8fae9f4b14ac7d547919f4a1e427dfc12d038506fe19b81bf0c721b343c98fac9f7b0cf41ba4fb381563eca7ddc35906e93ee632e86869f6f0cf461d4fb58a4e3dda7d9c11303853ec610b82869f5f0d041ba4fad8c1a148433e4fab8a9215727d4c5b50cdd3e9e20684229f4b1d0c24c4fa38d321d527d0c1f905913e7e15482cc9f3b14042204f9b826612927ccc52b1a0e340402480c1023e00a27cbc2e11f2b1bf43694f938a5634027c8c5490ab53e3e24081108e8b1b343a24f8d86ba35927c5c12d05993e2623f84ce9f0f11b42b0437786ba0dda7c2cd8308b535262eb8d48984b152c6124f838bba0ee20ebc54302a20ebc6c281d69f03045c0dd4f7f815609ba7bec1391a013dee2a083af0c96136c23b84bc9ef3149c7b984ff09413dde2a3855c9eeb3dc421041bf8662146c05d811d037d3dce293855c9ee31cd436543bd8bba0ef2360c6c70d813dbe10b82849edb1a8422b4d5f8a56357a7b5c52b03913da603b8d8c98770d5c1ba4ba78d761b525c5cc3b174e01940318b8a974f30ec5d38061171930ee02c805b00ba30ea7b3c05b07aa17340448dbb07693d962d18eee9ec7065c6f34f619e020ae46d64f5f80ae03ac04246dd830e3bb436e808a9a3301bc68c4f5d8b9a084a7adceef01e237027acc3130115041e08382b29eaf1dcc2f24f55806203c46e08f2c800f0224003808a9ea7170c7644f51810e0c4c3b98df09e9f15243434f4d80e639ea750c02f1cd61944690449389263a827a5c0331a953d26350870a9e8f170c2f54f458b8631e27a1c4ad07713d0635287171cc93cfe01783e11db93cf616c820e9e770fa42f641f1856e07c2790c5b71e413ce62d082bd010a3cde36e81f68e4b168c392430386da0c0a79ac74909793cce04383130ee63a32798c5971be13cbe2648d6a9e5b165c7774f2b8b6e014c1d54f2981163a9e1898ea69e4f17041eb80311e3f165c78f4f258066022272fc5971cbd3c8e6f28e6d805a015c7364f2180a60ea278fcde5010d3c760c6808a9e370fbc3c34f1982f6022278bc5951e1d3c562d18edc9e27168c6da8d7f082a093c6ef4f118b520fec3c3415380a2054a3c3c04d0f0d3c3e1cb8db50a3611dc786c4231e171cd43854ef58b523bd2784c255017d3c1e03c8da49e030ae47804f0580ee365a781c5a31b693bde2e98ef69e0316840fb4e938b463a4a207c40f0c0536b66d683009b37123c6cd4eff8b8e084a77ec5c700b603b477dc0871df3370c1094ef787ea381277ac3f1074d3bce1e785e89de335546da4eef806e09546bf4eed807a0adc0fb4eeb80c20b647374ee98e861d4a771c03f07923b8c0fb4ed39da61dba773c4f509a13b961a18d409dc736743b78df09dc317847424edf807e168c76e82b70e461a740fb4edd891e0e5a76dc5c31d95366e2d18d7f1aba0e5a519ca3300f91ca673484b31b361ca276ccc7d1daf165c5194ed59b3a1dbc2f34ed39b3a07da768c06d1c853b3e16c8ea49d9b04b41a285311a013b2e01f85970bd21dbc3a78d9d1b6a35fc20a824f1c213b262cb85ea8e4b00fc1cb81f7090e))) (q (ReplayFast.packedGroup 6 0x143c28284fd0a1627fc12a8ac0919706c40d98385008e00a245ec8bd061e0c843da826b153a1fbc547850f09fa27bc43389b71e4610f445d83cf078a2cea45dc0f5035a3abc04c88b3919622cc05d88ba9d5f03d40d881b31d5d3c8e07a81b10366011c757c029150e09543d14e3584aa2a1a4dbc0050bfa0c3c19087b504d626da45ec30f06421ed413580050a1e13f41c285750b0622f26c4c25515792d3e2248a248f6b2a740d981b11b4e143c27e843d0fde2a3c4f781b30362079c02280291b4e2a5407a84190f692b1e1c38a9894c327fc2238a0a94ab111c5a149e59aa228c24efca55031a291a4eac18915c1274e2b28212939f0f845b649cb805a00cc4fe49c3810e270c02e8b169387021c045805d031a2d3a3f7c7ef158d219e1908317050d1fbe00285fd0fde219c4dbc5a50c29219e4db8aa2906f013c7f347ef936e2a8c2e780050bfa141418b89e50b9e00142fe830f064209ac2d889cb036606c46d381e709fa0c7428581af0cd212844e780290fde0b344e18627033e196c32e81768fdf06c40d681450bf2219c41b8a610fdd273e2e781e7002a38d24e5c1b30362369c1e18e7b1372273c4e583c713a926e64dc83cb07c22d3a4dccb3107aa2cda4dbc005064206c418781b3137226dc4e989df1b4e09ac5b549df878639ec4ef8b0d87d60f8c59b49df939e0f244e549d39372277c4e983e513a9277e4dc83eb07d22d8a4dbc9b907862a3c75789b707d60f5c50189c11b122b0c515882784aa3cb458688269383143c28284fd0a162b047918b5a936f3abc54789b713be2704791c5bd0b2e3b547964eaf937206c40d98da71d5e272c1ef89d49d5f06cc0d88da707860f8c1eb8b311d5e362619083171b123812757c321062e0a2a54fc453144926e64dc8a9e9c732dcc7308b369a43015c5154b6b8b5e2daa59fcb31157a27ae02e8f2693cb1a1c31349b9951e06c40d989b913ca26dc4e58da71a4227024f2c9e513fa17b401687730626001c0c68b1293cb2a3c0d881ad0366369c59f89f30b2e00c42f6876f0ee6367418981f713ca0ad40bc8183031227ac4f38de980a237e259fcb3f1a433cb46ce8eae967f06cc0d88da71d4e2cfa5b5c42d01192cfe0168007031a2aea4dcc9b9151d278602e83b4937326e454849c3836206b4027813e937316540d881ad138617ac13a876f0ee61d3c6ce8313167e26dc4dc80391eca0e5c6db89c1090e27840278b57858e05124e1ceaf0b8617040d881b30e9e367438685ed0ee60c4c59f89b7139e270c4dc8f6503d22704027838700512cfe019818d000e2792567c5fd1b8929662d78944945f16542cb8afb00a62ae24c8c5bf0bd525260d881b30b0e37a24a2c42d074d24ee02e8939831a022245ec43d0c2d1f9e0d881b31c711c7e2bc861a8dc72bfc2238b0285a30f845824005800a2a3a08ac0f5083222f2002caa70fce0c3c19082710a1e13f42858ac7000a045412c82d1008e010c22184a30e3e24e45678b370dc62cd45ab80f511791b8e20083f716761b8c598493984b210744a488bd127203a447ecd5114211c7e28584fd008e010c251850f0886045412c88fd083a252449c8a550e3e39ec5264939891e2a7a47ec04715291b8e2ce85c107a61b8a3fac0a101d202fa38fc50f09fa0e341e3844312890b4600289bc852f2a641e48aa283c322f407a8a9c822b00ac28784fd136e011c0228043088627f43fa89f313ce045450381e116ae279c4fe84fd0a16280c251848f129107864f389fd09fa142c2008d9913fe280c25183c7091e264208ac07d0dc21c846908a02815f0f246f8400b878617b2002c9ef158e1f9c015830f064209c40788005015e0a5c00580bd1aa228ba05ec05d0b220f5c7a8400b80ba0dfc078825900560284168871f1676014c0288ac514b207840fa86db0dbe1b8400586b3062602f408a80848e3f03c41e5871e85a316441eb85c11e450a5e01582d101e209645a988fd0de60a5a47ec5910a1e06c428284fd0a1606cc3a78d9d03ea2b046d38b31088310741f18db485a3143c27e85d91b160f0c1f7844305a2354412c8a25083a2532168c0f10e3e2cec7538e6c815f001407882590fce02bc20d8b5716ce014c6268f2d0dbe1bd414b40af8a1e13f422080f104b20c3c1908271117900160788259158e1f9c015830f064209c428781ad09fa0c7447e81ef03c2167477786db0dc20c4c59f893b088200141bf805d1eb602141e583d1166a2dac02882d114a20af447d8939015e045400540058a1e13f4220859d1dde1b8418986df0d661b6c0f080f104b200ac187832104e23fec1e18005010a00ac0d688bd11621e9420d8b57015e0144005811514a100160028057017e106c7f94ffb8b3a3bbc37083130dbe1acc07882591eb639b400280bf08362d5c5148b4b07e23d3249dc8fd0b3a3bbc3708313158e1f9c0158d9912763d6c736805d00b62d7e513828315b124ee59f859d1dde1b8418980f1005624ec02e83cb07aa021459b805114aa061c58e493b861e0964190827116be07bc18784fd063a142c5a783e1166201441688a4d094a0af4248893a9ff33fe45a583e7169d3fe61e883d516c52cfe187832104e2096459f4ff394523d345a54b3f861e141418b866906e61a1c4fbc9430d1e255247ec0f104b21f9c015830f064209c428781b109fa) (q (ReplayFast.packedGroup 6 0x5e454c85c1076a12b46a8816f142205ec50a49ff80ba016c02b8b5e8e4306b406941a3834601742e080870d4a0c4c6d1877315b20ed2371caa7035a06cc57f805d0dc61c8404386a706261d3c6ce87731046273c06a8a2f1be1273e20a8433086e2c0c6918afa90472a9c127826900fa2ae2390c1ad036627fa371c05d154e06b40d989ff154e06b40d986e3019e22f40668415086e2c0c127826915f6348c55c87230d3b1a7403e46e38b8202ac0d181ad009a012c5178afb15721b8c069824f00fa1b6c3708da30e420ed46da840d0a76118c78b46e3809a2bec2e08aa708662c0c7618e8c88a31e8c55389cf10462bfc587805d0dc600ac22846e3961e22f437144518b8202ac55381a3035a01340258afb1572111c581843301a6093c03e86db0dc2368c390845090472a9c287850509fa142c07580f7104628845188b69117a00346a84a218b822a9c0d68a21153a3754069802b009a012c1278abd0b2e28ca510c5c100ba02ac0d180331cc21dbc3b6874f1b4611461da8451089a3c5a411caa7035a2d6c5a58433117a208c069802b00962cc41278abf1cc2368403e49cf8f4606b443381e9152228845ad85bd139e39842ca876f0ee61d3c1898397010e022c243805902f229cc58b81871c4629324e7caa7036206cc5988385009a00a44e780551e3d28860558aa7034606b40d9805d0b82021c35386a506261d3c6ce8da30ee60ed45638ae515b22d0c510843700fa093c06a4ad98a7617042ca8ef315b236d2572c53b0b8202ac0d1804d00962d0c56485951e063bcc56cc40d1e1d2b1e55384471cc22aac026804b167d2aae6ea8a9d886610dc59a4a9183d22a9c0d881ad036600ac01980311442273c2298a0700e200a41c28b3f04d2035421984471669273e28781ad0a0a13f428581b31582273c5984a21835a06cc5a189cf1591281e0d681b3144a273c50d49ff805600cc0188afb1572273e21b89c184d203523d1c9cf154e27043d18a2115222d4a4e0c9c1000a01c44e780550132281c54e89ff15b200b47a08086953b02640028055139e2704038806f140e27bc01680870d4a1c5c6d18a9d1cca29a254ec5c11cd239945704a0796a6281c572802d0b9a3bea548c3e916960f0c1f188fb166129fe2fe842d0c2529862ca8db48eef17343bb49c1800a0c8418b821905091e8e6e387a314422d4c4ff83e907c62d2c5988b6b138128861eb83d516d9282e1908284939f0c5c0028073064201e414249b795ca2bac7308ad492930fbc47d4945939e2cea47dc42d1b3d232e20a86188f3f2c9c2298a2088971e7c225845316d122f62198dd491730eb420348b1893e2d5a427c18105b23d7c6e1820e904701342178dd48fdf0c8418781ad0366033c069804b04d91f9e0d881b303d201e401447b58b4600fc6e08d7e8f5b060404547ab87d2170c78f47a794fe2bac08a8b728f472c241eb8afe8897112c2248b5a8f3f143c28284fd0a1628a45188447144d1e6e72b8e1c8dbf196c266437187aa1e2208ac18309663d9a04cc005151e27bc07480f11432019c4de4005800a2a3c4f780e9116100163f786df01322a3c19081b1061e06cc002802903ce09ac45e87a2800b04543f786df07ee001418e809b08020f0c5478321061e06b43cd879f13de2a545518a990b2a0dc413588b901761e9a1b8c30f062e08945458371152201943d582fd04291b7e00287ef022a0c7418783210dbe09ac0fd87e703fa079c4a487b50c1e16341c3823303c221c236fc0050fde045418e8a8f03620c5c0d986df03ce16c40228233041600a41c387ad1a1a0784427829310451eb61c3831d036206cc0f087ac8dbf00143f78115063a2a5454787b513de105401c8a8704aa3d9436f86b30fea22c245cca87152a22ce01f85a314c23d92458cd5114311ed623681148c2f0db442745d59592114c50d431d8b5e011c1fe8944852f354418b8fe883c30a5c54a41158fde1ed40f488cb022a280400285d50bfa143c27e843d151e0c840d8830f036608941358a9d03c200a42ba861683c3313458d830f035a0c740218a510592078415b88fb016e22e208ac50f09fa1fbc3da81e9119610f4547832103620c3c0d6831d036627bc07a822d044a09ac50583870052010c04c8095059222cc08a83db136e292c45888ab022e22e208acb3b158a095408a4a0b94162cec5628b53083200e412a85a31afe0f14530cd5d1b69282e287850509fa142c5058a611d02392439185c10d3a3cb45604a6196622af42e08a559dae3cb2505c3cf07b62cc24fec5fd13e7169430945d58fde1ed40f488cb151e06c40d685d5044a298452a89f3140e282c4fe89f9007e165c1ed8e610ede1d3c6ce839703ee31f424382b513ce010c0a24a55951e1fbc3da81e9119617541128a61158e29545558eae94ab143c54787ef0f6a13f40f488cb087a17541878321044a09ac5308a55158f07a40d881b3070e178401480991b1529865008b3516d22d9c6268f650b7a165476a4a5594c2045452a8b30955709542238ac8953b280412a8c4c936f36244fe45d586420c5c3da85d50fde0a2c4db8a9d1532111c55549b787f2383a3dac7b510cd22f671a89ee8f6b3ccc45e87ef0f6a2a6445dc3f31e991ed654787ef153a1ed4187832104d622f44db850f09fa10f456389ef152a2a8c1ed88ba9d5f) (ReplayFast.packedGroup 6 0x6b4225802d005e035404c89e7140627e40c6808b0d561c142768145056a0c0a276c05501aa112c0168a03013227e40c6808b0d56363c55380c90b9e2804243855509d903562258031150e2a9c064844b006606b40d9826913d603522e7c031006606b40d981a313962af421989c08897032455385cf117a1a742e783ad10ce112c0d786dd80e2374a34ec5cf151e2a9c02a85a50bfa184c30a8433049e09a434e8aa7086e10cc02e86dd05061e7c3da8b4f16691e7e07b89c28dbb2a9c21b8433082a017436e80f715ba2a747ae8d3f1e051b7602e80870f6a1a9456a87171eb91a7602e8c4d01ee021c35287170892286c1418f5d156d175600e8dca8b9f001455380550baa1a740378071003616942e7801d0bfa163402e8099010e1a946d187170c4e3d74534876b0ca62bca34ec321062e0a142d285fd044e371c30a45d586420c5c145805d0132021c3528da30e2e0014038806f0baa0ed434e8eff14d212cc570469d800a01c403787a68bab17142e68aea88a32a9c0d681b3019e033420a824f04d22ae42d182d19b6a35746bf41a387f62962064c00d000a01340648afb05a200340028049019229140258ab9009a2bec57b8edf16090326006800500960124026802b03460324228869d0dba01743cf87a30f561ab42ea47ab953e2d0a3d1c00d000a012452e845314211ab639081870d5a1b8236ecb31149a2afc5138b170b4603ac36e469d801a00140d78dd288a30034002804d1371032602a800d000a2a9c2d285fd0c26032430a41a380aa00346cc81a3001a00140258049009a1a7407b84508d3b0034002804b03460134015869d0f46062404586a70d561d3c38287ab16263c5455d47ab801a001402680490096114428584fd09461eac55e848f061e141418b84fd06e615641b6855513011eae15b83028f472cdc5618b1d0f03168c36e47218b463bb234ec00d000a012451d450f8e461abc0454451966a29446268b1b1dbe2d8a0d1c00d1caa015655387a300aa0f0c21a8b0d00aa1e8c55383c3086a251202acaa300f6068c1c3845100aa068c3d1850f0f561a747fa8aa7153a0e1c3f38283009a01240258a2515f6292c55e805701d62cdc04381890d4e3ce46ce872116891a763d181a30a1e0e1c34e87e7009a012402587808d3b1e8c0d180550a1e1eac55381b103661a746d388fd189a2b742cb862a8d3b2b546a8805b15f61a7451248fd8b5e3c6a3d5caa7153a00346ea450f83460c8418b850f0f56208e03982848f57143c7fa469d8d3a1b8e07580868d3b1a9418987170ee639944db462b80b634da287c05503460e1c3d180790fce012434e8a8f01d623f437183870fce012c03c859501d6143c31585bd0ede1dcc7488d9d0626123c3d580891aa23482371c3870fce012c02482830dc6208c58189c381d628a2411caa7035a10cc069824f1046015c0758ea11609208e50d8d9b14551b8e52280eb14211a763d181a3070e1f9c02580490b2a015455388230d3a28fc5288e61086629741418a1100ae1ed412786188d3b068c1c387e70f460124025859510460154553869d0d4e1d3c6ce89c309261c343718aa715862dd4390c07d0b5a093c04646e3871a38e234ec3870fce01240258595104601e4043808b00ae062469082830c573984287c50f0a0a13f428589e480ab068c3d1869d00aa0034026804900961b8c390862b05061e042ca85ed10471dbc3b9874f1b3a0c4c1cb808b13be1eae3d58a088f032af45258597168616f42f4876f1b3a31f4589462b801a0134390804b00920e1c5538781157a292c512859700ae021c35383131b3a1dcc0fb85e9057a16fc2de8b45168e18ac5a14781801a1c840258049070e2a9c0d688231a461054069824f139e1a9c1898d9d0ee601f47308e8d147e16fc2498780939f021c02b8a18904706bc391874f0d5e1dbc043808b1d1a015c02c81790b7e285451a82ed1c191eae08d81f68f032b245668acb0c5717f431585ad1b891c860d780f701da374c50f46e380aa003437180f701da361a371c7a300aa012434e86e3010e022c02d89d514811b8e3d180550096012402680130d3a068c18987730dc61c8402d87aa8e430c4c3b986a70e9e0e1c5538ad5136e29042fe85d909263a3457785bf0b5a2bcc315858c8dc72af455b85951e8d015634e81a3070e1e8c55381b103661f9c3908415086e208c3718055010e1a9c352874f0e2e348c55e8ad503ce1e040148073140d01560d881b300aa016c01481e7156d1b8e3d1869d0e42208c0d183870fce27fc3714823954e06b40d980f7019a208c6ae89ce93ff2a9c21b84150d4e0c4c3a787731a463d4c56a47219baa1e8a371c08700b62a2a34ec1a3070e01ec228c02b0fce08fa0d1c7a300f62a9c22886e3034600ac01980310d3a117c39089eb886e2a52390c1ad0366035413489eb15791a765558aa683472a9c0d681b30e42068c06788bd019a270c12782690e461a7462649c3882a298454e41a38e4203dc0d186a71385068e07b80ab154e143c0d6850509fa142c0d9874f1b3a27fc54a8d23082a0354127826900fa068c56049ff88be01ec55389eb881210d2390caa7001a0134024804b14421c8420a89ff0e9e29845988a9d157a03dc4f54a2180960124006824f13fe367403e8a8693ff27fc0d881af0d4e1c9c043808901d6)))) (q (q (ReplayFast.packedGroup 6 0xd2c68884671532341457d893483bb04b40ee8095034107761a283651d9a3efc6958ddf03b90ede0b183b709a527ae1a68a988a0f13dc28384428e330ad41a1868f015a0dec44d889f132a19d41b384670e3206b40968b0d1a662b6449a8977133a037c20681d7051a269a38cc37b06ce19d444f82450686244c292829b03f234e44f5826d015618143d180050d961cd4545899d0e32183c56e4b0f83da1fba586c34306ca3efc69580c1018a13d427d8759151e00a2584c4f51f392c161a182070c860b2a0adc15b1ced2c0e4a98a4d12252b660658ad895ff119c4ca4afb81b23aaa57bc2070c860b3a579cd3d0da92bbe2a1815115cb2a741d784f109892b860558ad8953b119c1d78456951f06c41558d308bf7038c2fd4205840a04c41674a73840a375a534ccd50cf6335a4d5c125026a00a2478c52d15392376290860d151d226623b88228f4f008c072447b82e6076a056c47b135602b44b2469586360c341908ac88c6b23c40a888dc8bf70384014457183b604340b9424d842e0bc2056c0ad113e09342bb857114e50b4e16988f5134e25dc207814f185109361b386850cb2127406b8fc9055a2b1c2998501065e254c1d98a69049a180c3688d110c0a1e34387832b081e1f9c51f89a30c6e173e28e867c88f726ac23d89648b3f17e4337447b86ce0ab43118625076617d43218672881f23d417e89768767227c44d858c855b0ab431f8634815b1e9c056834306ce19d47e486850a0a350c44f83b30c1e184435543b39f92227c1a183670cea14146a18685048a103c57286aa815b1e9c0568ae0876307e416740ad8c0a0d9c19786751f92035c28285330a9a34cc6988ac70546267449a80ad081a037c23181a703aa1b4436a86950d4217ec22d40ad913a22644ce8977126a269c20680df0a42118c0a881a703aa173c36883b107661cc43c686f11516107c33e847d08f600e4056859f1f452b865728ae095d7196c73c4ae58ae215dc2ba8a738c8629ca570c7a71f9214145704a6994d224d2570c34306ce19d46a182451f921a142808603113e1aaa3f7c2ab00511e9e1b386750c4a188c3f787a70c0a1844570829b00091e9e14d824506861e9a570c89f15b91fbe14d87ee95bb0d0c6988d43055a16323f7c6230c4a0d9c33a87ef0c2616b42d286728fdf09141a18ee504da1fbc0f382071a620ab444f858c95b314c40e54ad58d8e2932566c13314952b2e0928028958b340456281c89593350c76083269243037c4904ac7869a0d2c4904ac580920342561c1c91a0201246ef4ac181e62f0255fc2ad064d2af60a881ce84930c9c6a182490b192ae6689836e9557007c0b94aa389ba30c254fc40b1d06100a54ec39908752a6606f854303a92a561498952952318942c64a8f81722a2e2318fa694e719cc33685f50d55103e311840e94d3037c0ea4a0b868a282a532c1510a7e074a52ec133094d2966100824094a319243374a4d8a4a3f6a525c399094d28fe2fc86728443163451f822105e1291618d8272947f195c330858c946b0d146804a3383f209020ebc35103ad0b961e482e4909f016c427493980b624e249dc3d5127528c62d18ee2945f17047794a2b87b63922514c3db1b7918761ef8ea4801f003c30e43a38b660e8a4e1c52f138526462c98990944f14fc7f84a25868a3e2a4fcc3331f01001e0168006888b0fac22241f1807607c2121c0371d2500f601e8edc80bf017c10941e583ca090a4f5c29b13f10cde19b89ea8f470cec3d14a21807e3c0a50fc0651eb9286e1f08e26892700f42494a198bb23cba50ac0691ec5284619c8fac941714bc7be476b80c61daa504c35b1c991d760d6875c8eb306bc3ac4a078682071a182c5b1060903be2d980ee94070ffc74f4a0180a637ba4ffc35b02bd27e61b38625043635324f5c5231fdd279e2a5855c93cb367c21a826a843b0874033823a93bf147408c833b0375275610b8dea939f15241b1868686570cac149836e87470e8c2988fdc9397147c7ed479f8a461e7a4e1c1391383191425249bd868e3e620aec361055205744dcc65d05e526de5f581d2928b07545d380fe91fb14fc0a681d2917b0d7c7b748678aa20da43434823881a146c27947e789ea13fc3228f9a8f6b05741b082ee8f570c6c18587a783f209b23d1c52503791e7e05b81bc8d571964719469d86d23a5a182c04b04d2082a172c0330b2a352c2e085951be200cc3b7876d0e9e368c1cb84dd13c10b8e172830505c5173e2a18d8503a113b629d84771fc212fa228c0310b2e352a225c05b1cc90a5e3a78d9d0e4903be0288ebe81ab0ffc72740c9807e168c1cb406b80d204140cb817280ab0b6410a400580aa26f414b8aa7036206cc0358005117a375421b80d503d200a41c3822d019103560358ff48193375455381b3035a0334127841501aa078407780c9158a2cec168c5a305a101ae03580671e650c0e0a58a64852f0034020800481ab06b40d98269019903260d681b3019e1054066824f03620a5c01480d50b2a0b443df8d51019103563df8d5101a90b4601f82d081df2ae457d803f08a1035659a80ef1449032662680ef1435026601f85a31afd015655380c90132035402a89b903463fe204cc0d501322a6206ac0d51aa20c5c1c380c90fce282a06ac38701920c8418b87e71045026654780c90362) (q (ReplayFast.packedGroup 6 0x2a62482c2f91571215e010801b1a251e9e14d8367048a085c45e8d4d0cba0bc417a81ed00de1e9c4c341cf839e0cbc1b380ad10ae1a1c34289651226226c44f893509fe13d44c3834d153225dc36882a505f21b1c6d08d2f15ca268a42bc367051a192432e8855958e02b44b28935134e25dc54c82a505f205447cb41cf920a02b44ac83331c92249c42a885706ce073c343868509fe13d44c38969189a1b443638d891a5e2604572c1131b3612924c3c29b06ce091410b88bd05e20bd418582b100de1b746e9897b83fa09aa0e7c649124e150c29280ad12b20ccc146865d130e25a40e78a6502a21b4436a86d30d8e1a8434f8d2f15ca044c67e897a9d7f09dc75080d710ce226c44f862305361aac0fe85f71d5a0a0c11c471385f21c4a70cc26b0bfa16c43094a918a7639e2474c65b1c31073e493896906a22a4447481cf1c5227e2170c2fb05c1356e6ad89f89b430ccc6c48d5b1b413abe31984830565353614d821706be3532755c3f70139391672282369d433a5c1bd4e9f803e00440674e978ac609da3bfc53d0efd3a5630286370cf93a4e0fd809504813a460f381e904713a0e33186709cf31034231845a9cef01040674e65855e0bca5ebc37f17ad395e1ea8e558b9a37d26e5c2391b9608fa724c0df124d38e606f8a269c6b035c13e8eac9c47148c54543618ba616320b5c36102d52f5e0328e95143d09de13b8912961b17e411f427792a609dc5eb8b0d1499375649a8c4d12ed343e1b1865d042e0a7c6874bd79b8e262a0c8c1910d910d2617d82ff12d10b3e15789d484ef371c4898d6f1baa388c0568349035e0dec1b480d710ce194c13b8bd7059d38ce17c897697af25dc17c898a859f19d46a18a9512ee254c152833b016a29345eb86c90d8e0b3c37c87110dba17dc6d08e271302366c3394e2786960caa711c0ad06920dec707c1af0cea0da42a88ead01ae0a340ed8b4b02e6042c6f7c27f064d3756593837a9b9701147ec4dc7853e0de26e2c3551531370610f82849b4f197424e828305e11d6e2d5826e8e271c4c3ad4da1823a3f126cdc6410c7a1b72389c71306dd362e32086729b130ccc28f811d037534ee69d8a4c9b0f010c09e4a6586a2299213bc36504ee035c433827d0c621a740aa82b29af3054429f82e11f2a074a6b7c0ad12c93576320858c8f27149419d87930f45012e0258049059134fe2178c809523249c474814b12d11b763118a908cff003409f428b85161b7414342d3802e003406842cf80460054066415d8a8a0d540e940ad9a7e0b4c15a8d5d02ba2a546b7867f1d5a0b3c05684711af22bfc63a4d7986ca09e459d42cf9aba262a0aecd5d1ade19fc69f815d05a62a5475682b5131602b4167827d01ad35be1bd8d5d867a2d7c69fcd3f06be357410b8b3a9abb0dec7db8d3e9a7734ec1954d3f92ee24d46ae8d6f1a7e0d9c6bc88f5029630a414681709af3103c4c54d6f82ba35767e38d3e9aa335e46804d3f86f634f61ac8fbc84ef06bc33a827701ad34d613d849c9a57092c06184109a470d2c1b74a95952a262a498c14f029624c2690c3991add0b3e238840f15fe334a104c5ad0c2904d609a8209059d344e0728fe899af019c6e94cd58b6218523bfc64b0d05088615486430c7e08820b4c6790efd059e0b48167005131361a88a98957f19dc55f4beb8092012c16742a783520a9c3834acb890614423aec6d303231a2c0c8400f94160d140d685311d9a1d740078acb146904e6322852f027126de1b18fb88daf14fc26e89b6827304e468a43078dae0c1a5d3c043027d2dd60698bce96e70bf41b7454f8a761d943a3845b09e2130221dc4171441077e296843a82d7153c0b581de8f271b343c946c1848a0a6c13641958d8206525b3c51f16cd2db606c80fc96d70d444a24b698a3e0cb45b3c119037505760ae898a96c715f42c1862696bf0d6c1ba4b5b8a0203040544b5786761e7a5a9c33b1a5d26de23b89b685a70b4c2b1898a969f0aa417747938f2619f25a5c1db00de345a5a3c343026a03140e14b4589fe076a5a1c06902d92cfe37d86c496770aa432e82f0966f17e411e4b359f2a0b9a598c3c30bd50b4e1b582d295bb0d9c56e4b278cba219a582c0c504d5265626e8d348f07052c17040ff88ce03fa169c2b505a61a3c1b680ad132a11c42338c848ddf0aa45828d330cee2c9a169c2d30cfe0dea0dbc113036d193606f854312890b4e0ae837b0cea0d9c54782d31a661974282868685a70d9c207864d18de0b4c3438685191e153413e827b02e22fbc62e8c2905be2482169c65b05a519361b385510eb2076c68b8173095a2bac32d828304fa31fc62d8c6f05b619342e587830dde0842155c2ab020a0b220dbc0ab036d2c9e1548d3306be19e41104b1b8c8a04cc1674a45868629141644b17853634e256ec6250c462b72581c64304020b3a57dce290f3d2b8605a8bc0944b0d9c2a887b10b1a17ec312828e8e3302dc68141dd865a1e7a0aec15d035a0d1409681dd0552289416485b506be0aa41bd82ad113e19d424e862515910776347815d025a0d1438c8a95056a02b44a98977132a0d2c23381dd126a2a6406f86d10daa1cc435d88dd01fa2b844ce415d95f61c641bd8b0302ba2c3636289351a2227aa57dc68f0e322a5415a80ad06f62c0c4a9891312ee26541b386c50a4a) (ReplayFast.packedGroup 6 0x199c77f85d715010e4e33c850d064a140c27d81e7070e177431785990b6216d45388a7d15060e4c53b83f71c0913a616d8210842701841094063844a0c7c18c8d1f05de08bc6ac8da3064619dc33a8a6b09d2345456d80630ed60ed457a84ad0c53199c2eb828689d3347c1128a6b15a60c7c18c82ef1ab217b43b88d8f0efa140c28484e90bba2bd457184d1096a0b74472809b12d913a66ae83870cf219dc0f385990b1a2b5c2da8af109d22bd416e86290c9e372625a8ae289d319dc33a84e90ccd35761c386790cee19d40f385bb0b7e16642c68af515ae16d43338af109d312b4571848d030a13a268fc2250bda1dbc3a78d5d0b76170c68f8d149abb35646ae8ec5044a2a3268fc225070e011433c867709f614240f385990b1a2b5c2da820115e2124c68f8a429abb35741e082251adf2a6c0328a8c9abb08946ae8d6f1519369e1c382330cf219dc0f385d91f5216326b7ca9305b62ad26aec2251ab21c5c1088a8c9ab308cc3b685ed1549347e0cb81051d6d166633c867703ce0e142db858c872716642468417072534562e085c315b52d965b8831d16c933e65aa8b3d0796276202fc5cd00be347c04c4add80ca34da3bdc5910ee90b0e12b8d7e815f165405741078586041a381c11903222d9a380c67515b91ba62a5835b03b515ae01985c11c263a32107c2d900c2083a2b4c2d906021c042b587170ad115ae38187010ef61c5c2b544c7898e3e0a359c05f0fea1acc3744c6b98d63892679c0311ec1336e38b8e2499a700b472e4ccd8062021a645ce67098918ee2e68dc88ad718ec2b58eea98eb1b1c5a94c478a523eaa604c5291eed3016294855c9807151c7c44c018a5a128233fc0190cfd2fae0dc873d0aad2ec629581ca972b149c68a4b4f96a638a40e94b4786ca154475681db02aa17ea587c3670d090ee62e983b895ff146445a4ac18a5e3f3a49dc03112752af61a88abc8643149c4f3430f86420014302830f04e11b9603286e4955700fc7894a9586321442539c1651c8129a62d983aa94330d3447e49ab802e003406649a38bc216324c5c04d074d16e632182070b71261e00f801101a124d620e8bc892630d0c1368a7304e1249e19e8dcc924312040bb486b9356340242bcbeb1bbd17562d483a881eb03d42ea4855868a2c3c16682cb03ce26aa3f7c1e703d208f23d5c13319f91e9e09484a88e3f15bc38f4249868609223c1ccf319f20f5c5d846f7988e096c64546ad8d9e074a335c06100a903d607a8bc901e22e7207ac0f501ee2e0a2eacc7515822e52207c06f00e22d3a174c345035a350c3f78326857f005c555421f9b1238a453241cf8c7a35720e3c161043e0bd20a3c5a50b5a19aa056c0ad028e19d40e3892706ce073c0d68a95068e091419382a305d224d42ea829112ca103c34386850a66187c4c58dd513460ca436886d501be1bdc35082bf1cf22672207c67506ce06b454a8347048a0c9c49a86311b72037c20745d5838e0a4417481cf028e0d8c6b387a715290e8e09781ca86ef0d443c1434980661ab20e3c1470baa073c0e3837706921eac6ac82e9074611c457f89211c92334c17c8d6e8f57085c74588bc869302b40a383670baa1a140e382e905060d243d586710bf211c457f8cdb19a6333416d89768f570d9c342828310ae1e9c6d382f5056205846e580e50bee008c36e4349828e0d9c2ea868505060a340e382e90692369c17a82af0e2701bc0b745d5828e19743248367051a073c0e3837705d221521a4c2e9069225da1d1c47115fe300a1a4c1710692309a1bbc34106ed071e0a383670baa1a1413e827b038e0ba44bb8ebf1ab211c457f83a28bab02b40a38367051a071c49382e90c9217544bb46358062395a2eac5d50e250e8e60483a31809175649a8151134d0e8e16d8c00838f051c32e8fd1093a26dc0e782e917f237fc1b1827b16760bc408581ed06160ac42ea8161143234040e38a150ce219b42fc85f7074611c457f86dd1926327c5ce83cb10d51756312862302de340400e800d0baa050c2fb8d9b0cd5103e6848de2869324c431a42e9828e0da42a881db1d5a073c207898701ae219c0d6867506922a54311827f068e34246a1832705d2042c5a387ab0bf615d43094349828e19d40e7855101ae103c44f8ead05060da40ed81ad069229a47df83451d2e028c6a1815a94d3073c20781471d76154406b8ead05060da40ed8867035a0ba46f783471b9617dc3348d4f14d2268c0e7840f130e262a534c40f14d137be756836901ae19d46f74349828e3aec0e7840f130e383c1a2834918dd2c160fd8b0486930d2447a41c3818a04ac0e1495986d22c9c14681728e2725dc4c5832f0e25103e71a814685d30ba475043498692103c4ac4713931625941a587129bc711bc6f18bf49d7f037c49a485590aa262a6e5cdcb0ce53aee59381469d43042c3184e9783fe025411b46318c620aca719ce3506f135e61528d2f86a235e2689c5ad0c8d25a6298812b12d12bee0ab82ce95b30d1c56c477f86a61dfa572cd831cf12b1e331816e85830ca416042bf868e032c56c826b022607bc15f4969818e07120a3c14712d1268e71989648c5f177431747838da61bf43c1498786823aea3c1c2a505f61e0a4c0c2fb058125a64c589279f82073a13bc34116bd073e13b8ea11d2e3afc0e7491395f6))) (q (ReplayFast.packedGroup 6 0x13a4521802f00aa15aa274c5b107ae01742cc856709d20f5c0178a5714a6172453185d7088e297a2b3c5b107ae166402985d1005e159c52b825f085e17246ef8a631426175c2298a5e8ba30f5c02e84e88b970f5c1d685990b7616dc02985e300c619dc1d58f210c8e1024163842f085a159c2b58df50b6306340c38a568ad72b8c574818d0b22352a2b3c02d005e27a2274ce130bd911361dd8063138a019403185990b76275c1e9820f0bd9110602988b0877716642dd85b7070a018c2f1823f152619e428683250a0613ec0f383bb138a274431789e305b601544ee8e1504231db438b82108777018c2f1823f0776110402a8b5888830eec54980630bc608fc2db83850cf21434192850309f6079c317805515d232fc5b8805b07d638221ddca930882166428185b703ce0e1427d86790a1a0c9431785910b7611341dd8a8c889b164457a8b7700b60fac69b444195b611043b68717089511062cc85bb1c290eee3ba8e2c86030fac49c42dd805a03cc043420f9d8a1db2001c063041e08c400189c915a62c8c537805b0b860b74597830107762c54746877306260c7c0c18b1e8777018c4e4823116460c042e186790a1a0c9428184fb03ce0e142db862f16320eec3b68da31cd22c7a1ddc063139208c459183010b86110459583bb04c2387459244418b8617921ddc50303ce0e1427d86790a1a0c942db862f163220dc524802f022a2c7a180c3e307ae2c5458c85dd0b310b76031800313922b4c02d8a6f041e08c45918e070dda1c5c189876d05ba0c041f58b1e860326445958837149200bc78c42dd841e08c40018b2315a629bc70387170eda170c1308e151649040e0168591088100ae20e8db48007083c118806300560c040018ae714f6016c2e58e2d03021bb418982dd167a00cc04483c319f21e3c15a810305363f641058b7b0ade3d0c3bc4103801a013c52d83bb02050b761188ae703020a6c50082b50f1d000e107802b0602015416e8ae90b22000c1f58ae285bb16fc1808e2d0e2e1db470a80551551000e2df85e70006016c69340038ee60c4c3b686bd14d60b740c08dc90005015633c8054860308c403189d9138a26ec70387170eda1bac3ab82db0b86018c2f385670c9e12d44eb405584c23352015c20f0462018c015805513b227144dd89e30b8638ec2ee87170b321db44e68c7913ad01561c386790a1a0c9428184fb03ce01545738a6b15ea01640c085dd0c5e16642da8ad715e20c7c571844d0d4d015602d80550b7617745be8a851c760604376871706261db418083eb16ed0c7e1f18f2480ab016c1c386790cee079c2cc858d0b1e16d418f84e90b86016c02a85eb14e22a0c53c844d0edd13a618f8a7b167a2dec0c080330112135e3538b6f089b1d3c50d431f863e2cf41f08b6e863f0fac1f18b388057083c118831f06320bbc031802b0b32084c5c584e9089a27644e28ecf1399113627484d7089913a633b867514f62a1453a8a711a2a199c25683b51c3602ba26bc2d90302135c3b48e3b16a9135e33b86750dd61bb435f83130006022425680330cce2d22226cae714d62b6c56b8181072716547a5402b80c62e2c10782310b7600ac57389c514d62b6c1eb844d07261a92226c18107ae001c04489f5005e097c521883715e217943b683939b4639a4571402b8b76018c5c5820f046200ac2eb8b7d13c62a145b083d71c760604376871706261db4180c00701121794507802f1702097c41b8a628057018c5c5820f046200ac16c89bb135e29ec53a8a8107ae114c50b83930ede1db43b9874f1b460c4c31d853b088e113453b830114e2014c1de800713da028c12f842f01a10ef60c68a7886030f5c2ca80330ad60e5c6da8477132a146c733402b8b7639bc38b876d0dd61c142b7823100c619e426b83930536185401583bd13b238544ee402b8b76018c01589d91c3a2772015c56f0b7606046fa802b0601135e0318b5516ba364c4e883eb16a10ef6031818107ae0c0467c82b5140100ae15a802b04150e4e4dd8a7b15020f5c6c9420f80c608fc2f981e7063e0c641778063047e16ac10786790cee16642c68387042617e42818509070e135c18f831905de19d4422886910ee192c5978af505b22a12109c21313ae2d441e58b388427084c4e683d51665084e1e383e113a1083e33c86770a0619d42e886671fda1632031c225045e018c1e18213041e0ef418f831905de0c8c33b85030cea14242678628841f084c1078063044a08cc2d88d1507860e4c2748b511e422c6456d8a7516c212d40818a4f093e19ba109c0630786084c72985b1870e08bc11282330cf219dc0f3866f0b6a16342ec832306320a1a109c22f044a018c10782130726166428185090cbe1332109c2131a2a0e4c54d84e987a60f3c5718b1f16ee2d94032877b1b9d084e1c982130b310e4e1c983c907a62ce21c9cb5107be2cca109c3c3008a0c8c18884fb0a1215bc1098b5107be0f943308b33169a01ac790831d0f0e129413886450415084e1e98aa0841f08cc55240638466018c109820f16a9084e03182331ab21c5c1128a1f15cd083e1198225045e018c6ac871716462b9c1078a7b06460c6414383c11b4d018e6ac8717044a0c6418f85ed0ede1d3c68f82ef00c6170c74782130cee140c33a850914de285c53c84e9150a0e4c53a84cf00ca) (q (ReplayFast.packedGroup 6 0x741c483850716008c2c385110afa080c5b18cfb17c208d4119822d19ba332c2c58c0b01ca152c238458b806e09543fa86b50dc235fc04c85650d6633422bec38903c210c41c58605000a13a41dd85870a220f0c2be84708b0f160c2ba83110646000c5b78615046a09aa2bec023003a152c072859b08a62fda1ddc59b07920eea0f0c3c308e500162748387070a078411a800488e73e1c239427f8b16160c2be8575004e007400a8587004611c423680e50c4e14a413f8a248b370e1c650459999660f2464a458f80623c022b5c387070a32422b3c54d0a21143634688a6891f153424744e9870a13a428683d50a1f0f1c5cc450d870e2e6c2748385070e0f8464844e9870e0e1426bcc9519420f2c5cf4447888e3302265c119183112c615483431f41124e2468b568923305c0c58c84891f0e1c1c586de891b02dc7ba448b870e0e142fc809b080d11363648743092d106e20d8c98877b19d42a487b087770e1464a406387c6165403143b59d020f6c6aa439381ce02121b0c05701da0fa4043405980b200c40c0808886331064459402b8b3600aa109c213196632ac1e78ca086030c0461684b519510c0625984b1186d0b6e16d8c13091a307a16dc491091e326a161c44917fd09862ce82c28427084c65683d3193d084e1f283cd194508465fb84491955080e2a4847084030fcc74c41ff81e2016c77d41e39d4636da015c039005506a60c2872880d70b54256806a80c71dbc3b687730e9e368c18985c1006638ac10789e11b6a11dc29d840d0a361d2a02ac05d005e061c044404f83c62f5a001c00300aa0f0c6bd804e80ab0154027c04f153501560ff80550006088c11381e700c616d40fe8203040206a2107c05903020c7a100caa50066080407880eb155e00cc2f6876f0e9e298450d8415140a377c5164201962217b4583871d0edd06a60f3800300c6080410185b503fe06a402a8223044e13ec284820f16162be413084a10425083e0f3800300c6080410181fd0b6a07fc0d48055044e08441078003044e01540f380630b6a06a40ff8203040208440198b7b14f6016426b8086841f09845378059041e17b2130c5ed0ee60c4c04587ad0779084627d85090942084c0198b2316f62dbc108850f1b6d084e019821316562c7c7588db684273ca4108c1791bc216c20ffca970353013c00181e70b6e2a6c031c6790cee0e1c4d1405580c626fa027c063137e013c00182271549013e1eb85ed0006013c2cc85df0eda368c5508e311569013e1eb805d0006088c02a804f15f22c5459581a903fe07e4057820f80661dbc3b9874f06262984043841501e203ac4fd8ddf1445013e02a83d70b822a5c01982e5041e26d41c98187009d083e2ca803303520b1c6a582e500660f5c2e08187135a013e057876f0eda1d3c6d1804f14c2278428d84770932103429d8ee8835316d433b8647090e02bc6a9804e82070b1c1824055952e01541eb85c100ba00cc0278a610916396c3b687731b460c4c4f0831f1526000c11381811362103429d851b0c6e1d4c34f8a51132901562c983d71cb1013e2ca83e31c55000e0018aa50be6079c2d5804f0462040c54980630cf219dc2cc858d0352084c02a8b00835306a41e585f910e106ae70f863a83532bf418883190bf20dcc10986168207000c549806303ce276411885ab0be6166402786790cee163410989c700ab0c4418c85f906e6185a027c6790cee0e1c1b040039526000c0318261009e27144e685c30b2a01544e883c113c60b6c2f385c30421015605780650b86083a027c2611526000c0a4804f06fe170402e83d7152e00cc2ca82e5015e1dbc3b687730e9e1c5c6d18e2b1b6a0ed428d8477081a14ec02a87530d3e13047168a8c80ab06a40d589b303c61a62027c26100c6178c11f8a930006079c0278ad700b6040c71687170eda01541f58b3880ab170c70e80551681040e59986770cea2d241dd84cb0bba394c2c7866707863aa2027ca93000616541f1810309d2013c3a7876f0bd63d1c68a83c115e9013e549810307c6165402783130ee63d1c226404f9526040c1f1804f06022bc42498a428603016c2d8831e809f165401983e31c56121c0018a93020613a40f3804f020a113402d8301063e05e40a18201153619e428683250a0613ec1c3862f16ed13a61f185950b7e17ac3b7876d0e9e1c5c716844d95e2286c571410387c6165401986790cee16d422685bf0bd61dbc3b687730e9e1c5c1898e2b1b6a38b424384150c8e07fc0fc82c70c36290c5748187020602244fa80571bbe2872226c5b507c6165433c850d0cee0c9428184fb03ce13a41c3858d0c5e16ec2f5876f0ee61d3c1898e2b089a121c163864689d30f8c2ca803315b63d1c3b9831306022d42226caf514c6016c0c3831e877719e428683250a0613ec5a48b33070e18ba130ca9300c6178c11f83bb089a15ac00184e9020a09842b385c90b22164c02a8b7e8b9300b41eb8f471a961dcc0bc818d06261b94736806f145915ae274849f0b95159e03185e3047e159c2cc85910b2628345bf825f086e1c7a2b3ca9300c6178c11f83bb089a13a413083d700ba16642dd8dbe84c316645718261005a27d412f8a01106e2bc43c2876d1b4638c457a85d715da114c2238a1d15be10bc42b426195c606342b58d4b04c2164c41b8af089d3) (ReplayFast.packedGroup 6 0x70460f82b7107d1bde0d68800816320b405885850aee079c30a86f68fe30bbc305cac705e116c604d8b36872b2e2412dc185173d02c641681e903da0b54058835f05e20bbc41181e70156004c00d8395013a394c2d8860b04b62e443ee808310d9182e0f481e718a631a45d18e250dda0c4c49d8cb4872b07ac40d81ed03ce182c1ca83268fab096c12c8c448c172a1c12d8aa6872b0f0c05a80b9015607a40f387d50ffa1fc41cc83c10b6220e412d8c4318923b1c305871b072920e60f481e718a631a464c8ec70e3628823f8c013004a14c469447d58fe21f541a2834110720bfc42848238b0a15dc30a481b8b0a15dc0f38a890c2a096c55440b1816a1ff440d80ab1faa3efc0f481ed0f6a05e405880b90036079c01082d51ec220bc4118b9101ce03945f4482f907218e443c482383d207b429885ef0392065c18482ee903702ac7df85770b123f54323858503ce315c12d8615197920061ab83411a851f2e3e180b50f950b8615282e08feb0be46bc47e18bf63ab23dfc5d31cc51ec631b86050f25033e00b800d019d06460c88b528f5b15f46cf8b1a8f1f3dcc32347858a3a1bc20afc96b0d26057c4bb477d86ca39321dec3bd0f3d1dee29d8467075e11720afc76b12063eac0af85290d8e25c45ab88c48ef30414680476b8ed625dc7e087758d2625aa32cc6590c4a2c3a3a5c3650e951dc620684630d761cd435080fb0842115c03d838d11711dae7e0896b1f4a074e347897883730d042958f6b1a021ba43948a0882bf1cec2a48fa50aba240c2938529034a25cc4b881d312d62fc41ae88c502be248c5ab86cd0ed614fc44c415f8c3e3ab40dc80d902be2a444ba41d38a92157429489710ac2117c39d86d103a6248c1b48ead01ae036430f840d08b614ec3b5c28d12e9074e0e98fd712e9074e7d28903069a15242ae852912e2149c4b9833b034a144c29f8a1908ee074c473814910461b3474381ba8ebb15241ae86868eaf12946f484a08ea7196c338474b8a96393400281da8373239c72680d90a36121c20a81b5016e06e436586bb0e6a118c54580fd01f61814148874b12d60a4c4a08245126205046fe474b9f7a158c4ab81bf12811d161a6875d03a51b5e2a383888933147c08e849884cf053436b425d84ba099c1934091812e024401440bf84b202fa394c0a30092001238fc3e11e391c7632e89ce8dc7015c37147059d1e370c7af40ed99622ffc0768ba481f303e435c81bc8e03197433846ef8a8e3a22375ce171ee51ab629c86ad0aad104e2ff80a5082500160028d188dbf00145a346dd800a21aa35fc00510a90926002824885d3001417441cf800a073a0b3c00502cd056e002815a8443001411046bd800a1b72355c0051b35003e002800e8bf700142fd4695800a1c02342c0051591197e00286948ca30014377464f800a1aaa317c005159d18a600289bc8c4f00146b84617800a37422c6c0050b1900a6002802888770f7421d45f38b86016c2cb80310be639bc30b808905f63b4c7a346178b2e37922f9c5c30b2e39ca2efc2631bbd174602d8f410219172e0368e848b9303dc794450f8b92143c5cd45c987c20f5464843a5808e0e9214bc105032e010c14b440f8b7a36743b78e14861f24f4306895e85bb063472b42718cf227ca121c2430ca20b72086c05b19990426084810d061234020dcc119037106ce002827104da028c6b9404b800a0d7c12282a91a662a3c0d9830f009600a42078dc0887b18642d7843c8b7f004470544eb8a9213aa286c3630d11007629b8556800b001444f801d0a1916c65e38c4b04b632922d5c35d0d09009e19180268b372b9454c44e5957228621c2c4e507090b4612b82d0891f106420b8bce88f7184c3604473992624d46574027800609b2011caf303a900762478023164e008c1b4855108e6009c00e847a8047008c00e80e50d26206c23980270fc2217c3df835d01be0a340b7889509c205345f3459986ba3eba0cacb67023206522c5c4e50aae1cf45b3458786d20a322c1c5191a0915f63228a5c893336243a284988aeb037c5fd456b8296303216dc2db183113a619e8f9e895f0aa41b189b889170f2c5d0448986ae0bba239c48b08e50ef673c87650d890e1e1b18b3a870b04645f540158a0a1572002c0051f5614a44418527111a0ef4400833b034a0e1c00a838500461efc06780b70f3e2f1c5e28bcb0d9a122441184af091e22521dec1ad0a560ef2002c8a7000a21c42c185750d1e158442f846b0c26001443885610f7e11ac44180150046158c274882f01a202e45e744e9910618344174473800a21c213fc0df17c9017e2a384ce800b017c2748005046a0de2002c27f000911c666c8cc504b62f6202fc05f10bd10c61b68c728777152c1c4c52b0ab9017e00284e9070e017c6418385078e320202fc36d00be09fe13f83870ad60f7c651427f870a0f1c1e98c9680bf0e1411a805f078e31c202fc38718e500161c28c950b3600141e28caa800b166c27483c3070a00141c48233045a0eec2188ce3163a2c7c6678ceb198e0e2c02f80650db6301c38b8eff04fe33b2218c3bb09d20e241b6823506f2217a1ddc4e9071208d463b438b84ae026202fc25700bd0e261c285990b35080e1b2815e800b0f0c002843308e5078627a8d00800b0eec0f08431082a181400284e90786))))) (q (q (q (ReplayFast.packedGroup 6 0x109c36141df88d6077a008c011001a05ca12ec00304b910ae19e8b5e8647016c6694315862a0c8a209c76b12050c462158412804f0c44013456b87ee39f228dcb4b0ae108861af82208a2b0d1436e44fd8a762a7201bc0371eb513ee1ab8d6686470c8c32f441d825e2b620f6c35d051907ae0f581ed0cea0d741934303871a1452164c367064d0b161a6890514c90b0617c82a5058109263fe8fe3105905b638c81dc828b2a6440b4025802a216a00dc1170321005600a854705be196c181401585be15243fe89b704920b243438649002a3dcc0b687dd102e22441338888802b0b7c2a487fd04920b241b582db004a006c4db81770cea00541a1814506d60b6c1a181e9033e066c1628673046a31bc6138c5b05b213ea00acd4309fa0052164c36b05b615244db830903ce07b4164811316a61b146888847102e2994448424985be0da42c4836b05b619d42bb857f03da06bc12487fd0a4a161400980210c2a03340a287bb01ae15dc0098ead01b23eac2b085291bba117c13e8d0518e231ec5e0841d1049126623b84988a1f0d2c69d44fb8026008406687eb0f522b8441044ab8faa2ef412b8bc085e314e45f942cb829212fa0b6c34d069620220a2c85b09561eea058c025028a004c16d80b1068204f42b585850aee16240b6854b0f1e3dcc2ae85291bba186c16587cd0f861f6408e850e85970b2c41d87f7022e143a0b6c2db028a0bc42b5801300420b6c0588341019a00940a2813d0036079c0b68dfb0f9a1e643e58bbd17720adc5e140b185b6051400981eb003600940f68c3b0a3604f42c784fb09fa0c9c1ad816d1bf602c22c7c2db03d607b42ae85030a0a163a28dc2db03d607b40d6851b0a06163e1ac83268ad7158c16d450f983a307c31c882f0c1a20a226bc50f09ad146e2958f77035a051400980250b123dcc2af81431a5212146808311068e1a5c28842db85b60b7c42d42db8a361582165c2cb05b5146e62385491ee615dc2c48647147e11b2181c3670d0d0516181814489570a4c416414590b61eec2bf85770b120de42b18145046a19cc33886470f1e3ed42a480090ccd05162b187bb003600940cf81a1028a279c7bb800902ed051600980250a4e14ac0a2430385be0c0c38e883f0a92211c7b982a505f2368444444898a4e3eaa181c2df1f4a1ff2178c1e9003600940f683570c160bc2058c0b10f9d0bde0f480130036079c7228e9085e307a40f6848885df192c17042e9854a368216fc68f11450b2e08c811b0fd10af629f814d0e890656273819484eb0c046508cb9097630c210ac165095505f628d8101881a3c32058c0b10202085415e883302fa350c33a868f108105f61b28101042a1f340be8025003609d215ec101042a1f340be8025016207ac00d81ed15260c9c1ad827582da20140a58c28842b1ff43ee8117004a004c080813d02fa30420e0c54d11d105f601281010162006c0be816d03820d6c6a18275042a1f340c58aa084eb0094009813d147907060e082fb05f21f420e0c7cd05fa20ca0bec0250026040409e80b103d207ac0f6817d03820c9c13a87cd05fa20cc1ad856b100909d617d82f906b21f420e0ca4305b228e20bec1c102fa1f720e0c1c1042b0bec3ee41c182021f340c58c308163004c00d8025035e06b4080813d016205b40e082150f9a0c0c4024215804a006c0d780b102da141428581e90026079c10a8ad1157629b452382df057a2cb459486690fde2c8458e85c302fe09d43e38b1302a21f6c26783f3013908560f481e7042a0adc53382d9156d085652082d9146d070601280b1002606b4080813d0f9e1fac4188117147502c618b81af01610406009802503da079c16582c90c8a04fa072c46b0ac102c60f4801b004a07b43f84009801202c431b8a3e816302c40f48013003607b4010809d0f6a03940f581e906be0a140588235001218dc33940b1801202c40f381e9047a07b416a85f902020d7c4ea82f11ca619740e0861d05d208545c98c6507aa3182174cc8719060f545cb421583ce08545cd8c4b1942063467942158aee079c71286e71b3a0854627858f173d085628783d5079a1e1c5ce41c183d2079c5de8bbf17862f2c5c18bc7031a18d2080c1e9002607b40f3802105aa0d5c17882ef1ca630ec1a080cd177a2efc5e18bcb17062f1c15c818d18d500261af86bf016207a400981eb03da008416a82f105de002406689f113de0c9c5e181e7177a004c3348bcb0fde2f340808bb9058a065c6fc4101856e31f40c58dac801307a40f682ef05e202c42bb801303d6006c2c4802105aa06b4331865d0cd23a443f78291042a0ba419386470a5e07040e280d100121bdc080400983d2079c1e1839905ee002462e8c43181e319476f8c5e85ef32246598c51192e3b7c60d410180f607a40f682ef02920bc4009801b013a0bdc3da861d0426117c217810109461adc27f8d110aba2004406815d10c12006347881d19fe228230ec8730d1e2132004c5c3090e0f0c1cc861d00123a9230ecc8118923b6460941c1890e07a4009801b0382065c24f8bbf17962f3404e8bc50b860f0c004861c842b07a4009801b03ce008427d831115122a345528d01158a165c2e18197082a02741e182151aae35bc1f98a968d7f0084009801b01622f4406686bf191a079c62b8aaf155a07ac0f6835f064e) (q (ReplayFast.packedGroup 6 0x32ec01a8bff1842176c6478187014232a4074807d056d02861eb85c10f36015203ec3ef1c09002e0428cbb0076316403e83130ee6002c79d8cb08017002c47d407d810a32ec01d8c5918420134658894911f632a41e18cb900ba39aa026c3e901ee195c045403b806a2ffc0428cbb184200ec050817d197e03243b78d9d1e5a01f45e9824f009a10dc6ef40c9974a32ec08a80c9195104560328c6d022a32ea0becba500ca31b465d803b04c236743b780c9195204562f080e91d9216f40be40e987863812064c3d71e6102860328c6d197602846ce876f019203a465440c980e23b82050cf2d00fa09845e9824f197e10dc7084035814200d45d283f307fa045201ac0a1078600d462c80851976308401d80570dc63d5406486a706262f4c65f8d9d0ee616bc21b807d049e023472f8cc081d3165c2e085e68193021465d803518b2308401d82610dc20c4c37180bf87d632e2050c03518b2021465d8c2100760194636882717a602846bd8ca8814317042cb8435197e3b54130403581b230842db80a1006a00bc5e98ba5044a07c4654844919620ff43c340a181922e9411280c9174a16dc06c8085197631b474786e70d6207c4654844919620ff418e8d9f0f0e32fc20a8bd301d2028405f41f18522172c2ec82888193021465d8c210cae03241e181f119520fbc15bc5c9196107c607585b7017a114c2248cbf198229fc65840c98e0a31b40758d9f1af632a405e8449197e10b46584085984203245ff81f118fe021465480d5174a00bc7838c6d1b4a01dc61b884f191d02160f88c7f01922ffc61082b719623c441fd8bd3006a0c045018d9f174a31640428cb886030c046368f1117a602840748415085a32fc05f86b50dc2089c0fa8c5886033c445e983fb0b9a019462c88fb1b3e32fc20a82590d650ade06482c283e307c411a8ba483e332e40648bff184201ec0178189046208ac64781a118b20adc0d58cb101da0f9c2248ca907e222b20d5cc6d17fe015c7888bd307261a9c3528d9d0e2e274c0fb41159952112465840c998420324033807300e22e946548c6d005e32e418083d5022a36ec31d40c9997236940648ca8822b24e464740c9819231641198ba5044e31b46108189005e395a064cc21019231b413c8c7f022a32c47888ef717a632a465c83db010b095401d80f10312017404286a71b3a07c46474115997230840648c6d04f231fc08a81ab07b708b45d241ab80f603dc1f38189034222b208ac3f1022905f61418cc0822b0a0c2238ca88193019463f8235174a032465483f1077e3bdc6588c8f035605f2064c06518fe08d45d2803b0cae032472a406f80ca31fc11a8ba5006201bc0398c371952045465c41ef80ca31fc0798cbb046a2e940d580f31976019463f8235174a323c086803100b6022435386a51b3a3c0466181ef1842054c1f88ec7195107be0798cbb00ca31fc6478235174a00c402d810d01121a9c6ce82b703ee15946fa417d80ca31fc11a8ba50062016c08680890d4a368c256863b1b4a32a2086c18d197103ce0798bd303de2e940868067009a170c2cb85e90ede1db46ce87171d8e32a41f9809d191e31f4775817c83df165c1f4862a81e707bc5d283e901e617420f7c5c30b2e019c0f78ca9079e32e41ed8c8f0f123b6461b8c21020a1b921edccb919520f3c64785c30f123b640be438b832e30820f7c04700ce170c2cb83f3013a323c65c83e51db219ac0becc21032e30da086c3e5197101960868ba500ca32a40be8c9d01aa0a440f7820d047105f60be83ff196105f61c58bff021a2e940328ca902fa33047a683c307f20c6465d8edb17a505f61c58bff021a2e940328ca90b8e0f6c18c8bd300823b2c65d83f902f90f6e0328ca9021a2e9403683c307b6365c65d43ff87162ffc01f810d174a01946548ef70ad632ec66083ff00fa36743b78e6109570f7c65c43ff849e095c12a8cbf17a610cc708438b821a2e940328ca900da0e2c6588a291c8632ea1c5c10d174a03640328ca9052208342b5828883570f9c65c410d80f60a440f7820d046d01ae1f08cb880cb01ac0328ba501930f5465c406580d6019464e83c719710196035806519620f3465c406587161734032831d1e2232fc5e989db03e901ae1c5829103de04345d281ab196210040358c9d063a3c4465f826f0956251a035c38b021a2e940d58cb108020eb4064806b191d04362e68031021a32c41ff81ff17a504362e6806501ee3be408643ff80620e2c7888c9d0b463b1c36d871b04c235fc5108cbf049e232a1c5ccbb07160f4c65c438b8b2e2b720d5c1ab1976165c16cca2f03e73b1c3b641ab88922ffc0d58bd300823b1c36d871b155632741ff8435197e16741308257191e00ec0f98c210572054c66141ab863232741ff82910b1d01ae0358c211dbe32e2035c5cd00ca0a5c37387271cde01ac31d417d9c9e0324034809d1972065c32f8c8e819332a461b85a3041a2ac464782f50ed20b6437381ab11861d3c6ce84b709720324510838b1dde118c0be465f9dbe308232bc189197118d67348c368c3b16541178229191e3164636866b1dbe3d1461b8c21052e1dba180c06f00e60c02305c189030630843948c368b1f323c63f837906da25f2158c65705620bca0dbc50109fe2ff40db8d208ae317dc6c544278a42103427940a5814a) (ReplayFast.packedGroup 6 0xbc1a48c2100621a9c352874f1b3a0264780824f006a32c466185a7049e001c64e8a21082a1c5c0058c6d006e023465f802b17a60b4c6cc8a1f195100de6368eff198100d60038c9d144210540058c6d00ca31fc02d8033048610ec5e98cbf0092392c2ef8cc11dfa2ffa018c00b18da001c64e802f00660282017c00700d63272005c007193a08b45d2806b005e30840038c9d044e31642d1822d174a00cc647822b18fe07a40058ca900ba00dc5e980350d4e1d3c6ce8a2104c202640188415197e093c6588e4b088d00d60038c9d00661b8c02c80868063001c64e822718b2168c1158c7f045a2e940058ca900ba00dc5e9803304c2026465f824f08661862005cc8f045631fc01886a90dea0db400583f50b1d002e1158c7f045a002c14c4031805e30840038c9d045a2e940198c8f045631fc1138c5903d21b8c02c8bff186e3bdc3948cb106322f4a017c007193a08b45d28033191e08ac63f822718b2061c39086e106263d7c5ff802f19523bdc658800b07ba1e02017c3cb00a9002e6588ba501ee03b413c8c7e800f001c5d2800b197600bc1168c6c805f002c65d8007174a00b611a823318fe019462c400b805e31640038ba5006a0ff46588cb9078600b465485c1001600c43b68da31cd2112461b8bff01e631b40f482290e5231fc52a8bd2806300bc62c8597006a0f0c0168df1195100be01a8007174a002c0178cc3093e03bc41b82c71a12026c0a0402f806a0f0c0168ca90b8232e40178c371cd21cac7ab402f800e2e94017822518d900be0038ba5006a002c0828197005e330c2c98069078600b43728ca8805f127c6b0402d800e2e9406a83f3005d001e0038cbb00a630dc0168ca900ee3692016c00b000e32ec0188c59191e014c61b822718da32e40f3806f17fe1ca45e9802d05b901be0188c59000e32ec1138c6d19720f54647818d00de08c463f406f8eee03ac7ac86ec80a7001c65d8cb900623164647805319520dc41138c6c80a7002c0038cbb0062316403d8149033e32e4647818d0b5201441f88da51e0e3bd40a983a9003231b466184870ad20ad45008d09027900c60038cbb1972014c65483f11e0e31b47828c37030600c40378d968063002c0038cbb00a632a478383f102a6330c0188085196206ac15c8c8e810b002c0038cbb00a632a47838c6d00b60fc40a98cc3006232e41f380890d4e36747808c8e80a7001c65d8cb907aa01740428031011631b40298c37030602243528da31cd21714660828317fe11246588301045631fa029c08b18da07a40058007197632e40428415006201ec028810500ea323c014893b00a6027c3538cc30d62054c1fd8cb1058607a413c872918fe2f4c5c28f088117002c0038cbb00a2022c6588f1103462f4c65f8b7903e9022e22481ef17fd02160058007197632e40288ef5195203bc6618c8f00a71684018893b05723cda003c00718da014c6548cb9010a316403e8450810b001c0428c6c800f00d41e1800b191e001c2f98c7f18b2079c05f80bd17a6097c50088371986164c3358c370e52022c2178f2b1416034a045c3c300f603b4086808a817f170c01a83c300161a9418987170ee638ec2f28c371986041407788371a12110205ec02d0786028649c8cb8800f178c03d8291000e2f4c11f80350786014c654805d1eaa021462c40078142014c00340a18522178c03d823e810f30dc3948bfe800f32a464781e9000e330414180a0810b021463f8053195201742e081e9006a0f0c0058ab30b6e323c0038cc1017e2f4c01680f1017a021c65f83130c5e1dcc2f28cc3106e18b4140825c817f32a42e0807b006a0f0c2f180bf186e32e4204842f0352121c79540bf80161ca4050cbff01d632e465485c100f600d41e185e300160634204808b085e0c4c07787730bca330a003c5c1006a0f0c0058cb9031a364c3b687731b460c4c7348453000e30dc0508bfe810b014c6548cb9191e0634228822318b1014e0f480350786002c1f78cb91962014c66085bd010a31fc1118c5900623b243b9831306c22ffc647818d00b2001c61b80a18e522f4a042c03507de32c465c83c30b9201f60c68c8e80a7323c01a83ef196232e41e1818d0b9209ec63f40358bc600be00581530cdd002e6478085197632e40178ba507d6002c63f8c21006a31642f98ed9009b31b42de827b198100d60428cbb197200bc5d283eb001631fc610822318da3a9c222402f997200bc62c804d1952021465d85c1006a308476c8c8e809b32e40178c591842021465d8035191e3b642dd85ca807735ec6364035810a32ec61083d307ca32a4658831d0ad632fc6608c8f081e31f2017c00b045e31fa005c085001600bc654803b18b232ec65c83d30bda1db41128ec718d900be005803b18b216dc01a8bff010a32ec6108ab3156a22ec1f984d5198200bc6588cb907ca3a6465c8487095a323c0c58d911b2500be2db84d507e6367c0338053084a027474c819b099211fc24d8e50801700ec62c803517fe021465d8c21174a00bc00580bf18da2e9465d85c300b6014c69b81ff0b222f4c65f843704d2377a005c085197630840058cbf0b22028466085bd009a32a41eb805d0bd21dcc1898e6b197101360428cbb014233042de800b197e164401a8bff18421784074807d0bd232c43b98313009902860058cbf010a))) (q (ReplayFast.packedGroup 6 0x3404062805a819b2e7c64a80cd1941028606f80a081e3107c33d849481db008479a40e99c42146c15f86c281ab0df41bf808307d90336023806d013902c63248d2e811b023405880c98d1e2292058c561011a117c3de846b110202c47d287fe811b02343de40bf80421d2425f408d811a158205ec81f00ae200a046c08d08be11ac42e888106fa0e0440c80bd0a46124a05ec0570ffd02c61be838103ba148c24640a186fe0e042a18d8503a902467858420811b158423588810ac211ac22f85430a42069c1c183810122023204fc38306fe192c262408d834e0df41c183810a421c243978421015621746af808c813314a46bb409189e60d3436c8a990f790236044808b8a4a14843f94089834e0e0c1c0870b0d420dfc1c0845701be1ef2043c54301be3db4385408587060dfc0a684be80fb117c2b0406f93f22cfc170402187020e0c3784015802a0082035c29b117901960d681090a21018e2918d0480c33dfc3d1402b868e0722004c00900550176004809080b700243a5405980121f8202bc0090371012e004804a80ab00240d9400580120012029c0090dbd013600481ce809300240ad40458012088201ec0090d7900ee00486aa801f00240074039801217ea01bc0090ca100d6004864e806300243134029801218a2012c0090b19004e0148009804a004c00480b11a5a0bda009c031002500960048379004a004a018c00906f100be19482c48043123c5e240138b0a15fc2bb858900260eca00ac473091e106a009c69310b50026004832f0672216c14e882c80131eec14880131136008442d8015005e3dac05580091a1221fc42d82db1a5a1f7401888470e3a0b7a018c34b05fa0dbc38787151a221aec0a2846316da1df2004c7bb0026226c010885b005e00540d68009108e0b6c69687dd05fa2a4c3478d4306ce228a017c015068a02c2010c01311363eec19e80b080271a4c42d8013005e00d2009c69310b600c414e87fd0f76004c01080cd105a02d44f781eb006b1a3445140318ffa0694349885b0f7616142bb81e90026079c010833d067e20fc30a80cd001220b41248847016a1b141528bcf177a2f0c5df825105ae1c1a017c1ad068207aa016c1fd0d8100ae07180e10052059c167400b847e011411c4007801632ec0038c9d095600ac63f800b197600bc0038c9d001632ec2ca8e7300622ffc0158c7f005a2e940058cbb04f2112c63640319972002c65d8007193a16546f2802d174a002c65d8007193a015c03e831e805700b4003802b001600c4205403383c2076a018c03118da00b45d28007193a00cc01a877306261b8c5ff8071001632ec3b7874f14c210540f48595197200f4610803701e211bc5e980a31ba601243a54037806a001c64e802d174a1dcc189871f191d00d600585ed197500c60038c9d001632ec2ca8f47005a2e940038c9d001632ec65c806518b2079c02d876d0ee61c5c1898e8f063e0c8c5ff860b17a500b60058cbb000e327401a8c6d19723d14015802d19620fdc654803503e631b2016c037197e00b463f803518da019462c804503ce002c65d85c3000e3274515803114522f4c6548bff01460c14134806d1c2237b421c8514806f002c65d803518da170c0158007193a16542f4876f0eda1d3c7638ca907ee32c473880011a6d00d60168c7f0056002c65d8007193a00dc2e08ca907ee32c401c8cbf082e0b4401a4039801632ec01b8cb90b7a33040038c9d0bfa17b43b7874f1b3a089462c803f144202646db8415049e330c2d6861a806f001c64e800b197600dc2ca85e9007232c45158bd31de21dbc3a78d9d082a00ac65c81e3007a330c610805518b2026c04c824f0082261c3924039800e32740058cbb0b2a1dbc3a78397090e1db46d1802b07ee32e465481e3007a39a46618c21186e065c14b81051ac2316201bc007193a00fc01ac22518b100be2e1804c805700ac5d2800b1976001c64e8ab1191e00d40178ca905ca018c057403580163a9c65d402f805e32c46478007193a00ac5d28033001632ec2ca8361041e2ffc61b8f4d198216f42f583b50ede2f4c3a78cb91e7e24e46108c6d03d21ca2017c007193a00ac5d28033001632ec017876f0e9e3fdc530402f800e32740058cbb0b2a37c42f58ca9001632ec2e1803a8057002c65d802f195217040158c6d000e327465c822518b2323c76f80af18421dbc3b682971b4618d2017c03b005700ac65f800b1976001c64e8595005e32a40188cb10b8611b420a843317a600e47784031801632ec0038c9d0b2a0b62017c031005e2ffa018c007193a002c6de8cba805f01b40178c59008a002c65d8007193a16547a68cc11a6e3984030876f186e1d3c65c803d07160272015c02f18b2079c0058cbb0b86001c64e85950bd21dbc3b6874f0e2e00ac5e98c8f1d1e38ec5ff8c370e5230843868cb8805b001c64e800b005a32ea017c00b1976019463f8007193a00b630e8cb8801700bc5d2800b005a31b2017cc8f001631b40038c9d006600bc01886ed06260282018c00b18da001c64e8033006200dc3914031806231640058c6d00b6001c64e8033006a32a40298c3700ee32e46cc8a1b1962330c4e98055800e32746da803d082e10646108cbf02062f4a029c00b18da016c79e40378d5e028201ac00b143e31b2018c00b18da016c0038c9d0066) (q (ReplayFast.packedGroup 6 0x23cc08181451311056e73f816e828b027c0ad89110a52234c19d814502ba11ac0868559126626a46e286d10d8e277c0db89a082bb234c0a283590a4a057449989a913260d542a28dc501be020c23389450da20a443638d0d13f2258a0aec8d312660d642a4875d136e19244c989750a86037c0418467010a2dac4b182911a190516294854b141203647b985630abe117c23589a1132625444ef8083016a05120adc911013e05844cd88d316ae02dc3628d1102b624cc4d4815d0ac6186406989510c1a2f6c0c28bde82b70cec5f8861f02b624ca0b0c359013e234c2a5842b1ee6158c0b080b7016a252a0b0c1411aca18640698bcf1772045c1874015802a11ca0adc54301be0ef20a2c6b901f5045608c8b4e821b14a42358f908213340c3d141039f822622079c4030bba2a7a076c52513f1035601c8d2a819b1a4c4c440c7934200ec339409f91a602b43498dc7131102461a5891e81171a344d4408786ca1df40ed8155007102161bb8bf280fb0a7449340738bba01ca010c0870d1a008445240739ad60f04039869c8043008404f808710ba07b4449853500fa19240458819010a0352045c0870a6a0e0c1bf80c680fb021c04f885d03da224c29a802106fe0e0443385ab1032187c0458a650aaa0332010c09f00fa021c28c81a507060e0419d88490cba26dc24e8dff0a0214cc30f870900421b1439d81bd01562174048846108be22042b18b09087a353a06ac07d0a4a06941c1837f0702322a05ec161017d01f603e80bd113903263228acc818f054453280c38ea2131205ec0bd0ffd02fe06180c7002502f63468693114a166442e40a180ba3f34009409f8d26021a048c37f070214dc22a408d88c61082045c38306fe03ca044c36500720762017c293005d00c60188e3c810f01f444e40858292388203ec1450116021c03e8103011a0e040428875100602f41a087c101be075c61d884a810b021403e8089020502160458087010a02340a284db10ea3e943f6408b810e040c042808b0122225c2a4835d0aba3f1c1ba8529107a0cfc43e81bf1055024608180870122027c050853f017e054442583570292021428f81a518760c2c07682f2817f021428f81a5017d028629f80850a3e069408180ed0eb9027e0818085011a136c43a8fc70e3a20d410f88428123021c04680911f8621d2048c085010e01f408184db012201f4081808506fe0e0450480c90dd1024640f808997e203543ae4087820602141be8383028a14f404381a50a3e024439f810d0112136c08480a1092e12540a4864b0226047431b86e9101613a440340898a7a00843a48103010a023440786e90292042404f84dd108630943e94087828a14f403e815b010e022404687ed02060e043f2818714121d3406c879d0d4213f2043c1670a52056c0a2853d020602140468057010e203c26d8114810f040c0b385291d3a044c0ad814500fa0214046837d0706069c048873f092e136c04387ae82cf056c0a2853d02060214046816710ca1fcc26d852b00ae04520b3c15b028a14f40818085011a0df41c1817d034e059c39787330e8e1d0c0c3852b00ae3a74407811309b6125a0c3c103010a02341c1837f0fda1f9426d82cb0dd1059e03e810306fa0e040b3417d82b6051403e810306fa0e04048872f02cf10840558d5f0ffd056e28e8084828b022c4494115820602141be838306fe3a741a081131876125c39f8747012212f40d3864b101503b632480a081ab187c32480d48193052406c84ec81230e0c1c0853d0e11021604280c90122218c2448852810b0244042888b0912200c2b0845f034a149c1c1837f07023dcc4f38533103e149438586a108ae037c3e040d587060dfc1c0853b08aa3f7c25e40a187060dfc0764085812202840428fa5111d0216503852b036a02347d2855d0ac202f43f188750a66117c27180850e9a1cb406a87c0814302440458fa5112d024608180910142152c02b8f730ff102860508091022a02341c1837f021a203c40987e514160d04503880718761f2440584e3029e0d4c17786ff097d043608685608143024404587fb00ae20542b0835508be02843dc4115811614f42a287fb00ae2052048c0910ac22064086c35508be02843de40918a96022c2b08f7313ce117c44385290f6e14f4048887a821314f405f40cd9b061152043c38306fe0e0404340918a460242045c0c910ba151c1c4807d019a04340f68109082a0e0c1c0808b0f3a1e843e081a50a8a1c2436283370ac61e92086c109082a27fc7da808b0fbe1e74046837d07061ebc3db89df0232139c22640cd83da042420a808d06fa0e0408689ff1f6a022c249837d06fe1fb43fc87c50106139c066410d882a022c08a8541012204343f2409186fa0e0c1c081a5016e024208ac80306fa0e0424941098a8e1574294810903da2212084c5470aba14a429587f3034a3ed443d851307060e043d98541004213cc36886cd1b8a277c084410d86aa0282084c81113fe1f5a081c0c910b902fe1c1837f017d03de05585ee81e705445328751097d03c67ef84c481931ef407888190a960324602888081e30234437834d08ce0282064c0c91f4a03c42938fab019103c6046886f0ffe148c0d2837d07060e04445856108be03cc44984db0a761c2c38487350e7e03c2079cfd70191016e1a38d070182) (ReplayFast.packedGroup 6 0x17e4120438186ee078c4838517067606ec356811303e61914525837f88ca25f21bec69311d50dde349892886e30544356436189c238e4367801c86b31cf47f142b38c660aca1abc68d12cd03264c180c912f9098e478826317f904a624081291ca10d3e00e87390ef50076234801c86930d342724339964e0a720d0c1a1106e19ca199c3630cba0cae0ab8e64864f0cd431c851d064e11dc26d8790828f051c6a743278c72173a088c30b02210c9660c8c0d03062e1a191cbb30f060f4c5d542af80ee05ba09ec00d0279048e15781231f1d0c7e0a88b3514c90c6e26e870286331d4455e4131881a0bda090c1a1024204c40094313893a197401d866c860700f47e443018e76116a17bc53b1fa503a638e80e885e70d4c2a084550efe1a0c1d680510c921332158c149056103de29384a481a723d447680f70ac61864470860d115e02e417988df01a614ac1a08ac30ae9034e0698bcf05ee02e405b88d885ef22a405d88aa85e7015c5ba40f785ca23d447580f711be1c7407488db11da22bc0ee86cb0e6a1b342c388f301ae1c7407488db11da02dc0d285211be6103429d8427084211d423b838d11de149c01d84a081ef1c74473834b11da03dc45740e981ae161c29580e885df06b41a381e085d3196c27542e591ee0b8634788ea859f0d0c16740e98aa20da433a80e885bf1a4c4bf42db85b6155a168c1ad03c20abc16842d3930e0b4c0b7426786aa099a16ec2ff06520dba16dc54f0ebd0b66346891485af053c0a6891c84cf192c133401b829e0bec00d42c58c8a19ca0f1c2c50aa6014423781e309c232aa168c1a9007201aa166c31b061a0b32167c1f903650b2e0d4800900d506c60d88142809700dc192804a8593161c14e42c59fae0b0e2a98dc705390b064aa869112850ade34982b6857f1a344aa423d842e08f215bc68d1211092619d824880c70a4c031409d868e0272111c3330445078e23481e283bf0e640ef429d83fe0dea0f7c34d03dd0a66107805080d7091403542978a4e1baa025c34300950a0628c855684f31a344c2426981560c0a07fc391071e03fa113c22704d1083e2b1820e832b18c40ca426d9b3e279413642698cea159a130c5190709097e2d2875a813b376c045404788fe011c12f809c808f011c02184a284bf01a40368f8884bb1a344d242518cee06e4013424f834203bc2034249866a2402038c07100ce08fa123cdfd170e2e5c0c58b9e848715bc75e422b8a16089a0d8c1b11b2908a62ff8612844f14247578326818f091c0634223854a045c4c042218a32162a10fc693118d07fe34981fe841f1a4c7eb81ff8d1a26320fac47f1d7107ce483898313be23aa0f8c5f70ce507be1a7834b1249058e26884cd02c639ea0f5c1eb03de0f2424541ef99460f8c5cd41eb9922325c1eb8b9883d306c456541e785f20ba2073cbf701ce2f2a0f1c461119d078633a82450591072e1a38013011604ac0e541d9868e34020eac1b90a0d073e11e8f2b080d070e2f8866e837f29cc6bd82148057022c01541bd89ee3b9a0dcc6110c1e00920d9c245053609aa0d5c5f10bea00920d4c24505360d1c582415982c60562045c0c10115068e0368eaa82b3056400941978d1a24da0cac617064d061e34688d682fb1a3447b40c7818202a427c802a818b1a4c34688c8813f006400681428047037c0114097806a2c3a045c0c5002501ce23780df016e2f240458bf480c3194c01e405180e60a44469805106f20182047c35f1f61018604b895080a301cc1488379013e01cc06388d300a20a444c4832f12660d340478911030e24cc1b381971f963d3c48986d10c46266c36380350c2207f4030408f852234246ba80290432023c11f819f0bf201fc03b817c80a31df42a5836503b603840248291012a3a4c0d085f90f7e01440bec4d7132505ce2b8803482bb0d941228347020600cc044803900922d6c68b403382aa047c019409785262622048c333037901ce6e380728117033c6e94073818e022c0a288d30e3a3e94039898901222444623832f1266244c4cd407386ce3d3c7e58623006a17dc02980731f860e7404b8406828b061c4c4408b8116033405688d282070d1c0e1408b934e234c2b1808b1f8224cc4a88911016a11a406f810881ff05740be408b9c66022a07bc5491f92187c06f85430b35031e4798103013e234c063814501ee061c4a88933021a0a4c1a68a9901be264c36a86bb01fd03de0c383651e9e254432e810d052625d44c982fd0696119c19587110e2a1b1c35d8a4d1222152c3ac877d1c4205cc06c810501ee03f20a2c0c70206234c04f81871336254438e88dd12ea1cdc17e86a31c4d031e081809f028a031c0c341078cee36ca063c24511a60cbc33a854906ce3d3c7e4810d0e3a175c3298623132625d4012808305fa17dc3088107122206540634107835a0d1c0658ad9064e041c13941458206027c0a2818711a615247e4899b1266187c06f8543081a118c1a68f85153102461a68090832f2a644994145813e040c0c3805b06ca152c4698f4f1f9224444cd871d0ca600f429281dd016e103423189750bee1b2c36487350df22a2c21086050cf60e342dc814512c5016e295805a81ff020c07f41878d1e26a2010c0210d3505f6010875482cf00843b34161804215b20aec0210d31051608b82c08207)))) (q (q (ReplayFast.packedGroup 6 0x145c0c98774803b020401b804f0a720a0428b801d05520a6404885570ebe344453287750242012a048c04f09b2137c064401d810200dc027821f1fae0ab44c1801d00a10206027801b0581013e69e804f00360d5c719891a809f006c1ab8f8d0102013c00d835703da01442cc89011fc61b14688846914ca00744b0831312ad020600d893c809f230400dc01b0585012608d890e80770be4096401d8a6a020200dc6930aa6006c00e81f300760b2402880d70c3e219c3248b27043e11a4270853512d6145c0a782fb009d00ee00d801d1fae0ddc2a980cd03e5007601d886701ae007400d82b50cea15441b48b2700920a0414c8693056605cc4c14049835e0d1c5a581030066065201dc69300360ddc00e8299041e087c15a84690a2e0124140834705de02443ba810f06a229940a886d10d5a1cc412e841d00762b0413482de81230d1c0d6824506ce12744db865d0666041c0e384f50a0200f404581cb12f609f4054404980360cd428b865906ee007414c8535043e0acc4c183130eea0d44532815112261b441398b4f05be1b1c1cc81130122292c69080ab0c7a075201dc52f0745007600d8553003a0b24028853501ae219c32982a9043e00f428b869308d200ec0c3855705021d84024873111ba0b7a01dc57104b9007600d83770a720aa410f8097003a1dd47eb805114ca05443688d110e621d7c017846904e6145c46e855705be09740978a4b1a4200ec0aa401d812e006c1bb81a7043e2fe424e89b70cba0ccc02884f50a02051c18981c7056e145c26c84770d2618e400e82610ec20b7c3a080bf092a0e34221409780360ddc154821f05023f8c3628d11012e1dd45328fd700a1025e00d821f06c62fe40b78050810313640c3401b9c6616647c680b103da01440408d0f0a2e006c47c836111b5006e28b82bf012e299400d819d8da22b54470409786c2239a040c1ed00a214d4058835d02de020447c891708d20acc52680b5030e24bc36584df0e6a05cc49588dd0b562fb449685710ca613fc2808399012e1ec460040818a2e02040d5819d08d2243c0c98412810319641ae81730b5619242b88653062a02040ce820d082502064a081d1010105ce311803b02e619b2106ca650da61bf40a88351054a0d742d5864905ce0746106829f050d067628b8535149a02d436286cb0d8e344435d876114ca11a406f801d0b0603ec0e884df052201ec0a4896f033a28fc41b838282df12741898623035605bc47c82b3125d06ae4a782b311fd05be24e861f0a2e14d40b78469121e037c16d84d91216155c3af87011a2206ac15881d082df14d452686c508d2037c6888765030e0b640e8411180d205ba058cf8d0b3222d457f88bf066222dc0f688d30a6a0acc4688313118a3a6c152835114ca04445a786d10f1a0e3c129867d0c6e0aec058866c8223069c0884279854213ea0c9c4d905a102061528351063d00d633886730b6a00d2027c01d04f21d7c3b180db0df61d1c34582e30982130c0c9847d0102013a16dc4df069d0b66259845c825b0ca469140978cb204b404b42d186a20dc2156c3670afa2c6c15687e70b6e0c0a160c69312b50afe46f801b124509ce4be84df04e50ade34989828037138400d42b38c72136424c42a98d26250a140c693120d09e629a82da84e724a429a837f0a2e25f43568557075e0d443af815f0eca1d1c24e84bf0c3e13c422a4261881a18e417b89430f162842044c0891fa909764c184d9131104764d2811d12cd088632d816315d5081e1a382d083e70df447a410f821e0aca02ec05d1a36004a0f1cd470415076e06f877a832f0d9c32e824c82af10bc251415589fe3f22091c15702450446152830714c903560e3835f0656004a044c12f0a5e38042518641131501264b4808902aa0354024408986ca02240ed811f006613fc088417d84060142096c3150c0501160968345035a0aa41af80451f3d04ee2fb8a58824334d41c340e38c7e0e72062c0e101c6048201bc03703c60df401b81e31f8e05f201bc037018a04ec0cb837d03fe3f5c066c517019a0d8410f4197818a0d147dd413b868a3eec1bb40c5806e04ec29c8d3d03fe3f5c1be85170d26033427081970c8a07cc062896a83e700dc09d8d3d06fa07fc7eb80cd029a13841a882f11c520e020cbc14d034e07cc4c186c508ee34443a382f7097e113c513413b86ee3f1c0cb40c5870e12bc03a812902dd01f66dc8712806f0314130836500fa07fc33a8a8f035e09141a18abf073a00dc107820702760162103c365035e09141a18abf00fa07fc33a855101ae1a545478611040e17dc24285b9085209ca062c0c504c1061e1ac8280818b031471a80c5053e07fa062c0c50a5a19141b285531a1a07fc19c80d7055a00f409d839f1d5a00e424087a6818b098412e80e3001e097406c8187018a38d415f40c582fa0b04062853708d20adc19d858304420a4c13c42bf86ca07fc71080d70c46189415680250bee0e420c3c25d06ca0cf41b9827d01ae14dc0c3426188560eca12ec42b0759061e16c825d030e05f415f80b508d209821d9c1e306f90eb675681fe827714b41d0813b1ac612a40088b44873b190c01e80d687270f4467b4169976e2e3c25d8bac808b05a40224391960629640218c66871f1b1c3d188b4871733c425d8c3e870b15cc2b786668707) (q (ReplayFast.packedGroup 6 0x231c19785250d1e235c38e88c500d61b4436381bb02262c0c030402d805a02947eb88d6814b34f4043c68f118d00b645788d31a7a231c1a680370d1e235c2a4871d1ee6231446882fd00e2137445a802d057902163228b9480d72994032cfd711a501661b581e70d1e057c4bc400b92a214fc02c808712860d047d2806b18762554470894100ca192c4a780851416002a043c951117e00bc470834d11fa1b54350853f00b21a3c4aa8fcb0c3e037c3bd8e79128e04344a6406b805e2542032c05906823e9461d895504ce2502026c47f0a8e149c32d82e9051a070437785d9062e1d5c300804c80af043c288405583be14046fb4053829a053c491403d996612cc651402d82260222014c02d1236014c190802900a600b448d896100ca259c02b80548053258401488e3007a258c26e89010282132a032c02d1236014c06b83690cea00a4471803d12c613742a58e2116962564082806509962402032c54b0a56376403280a51c7d00f6029806b090e00a4471803d120209240a08119010e256c029802d1236282406c802911c63ddc60881750a5223044af83790522029a043c02d12361a3c2c38966805302b44b0802d1236021c4ad89ff12c611dc0298a0906b623040148901034a14742a5855d0ac214a422f895f016e02c406b89670a7a0dd419f830f020102c606c861f0a7610347a48e78810f00b448d80870406258a043c053005a246c46080291202069405689610a3a279c294895f03ba021c36240ad805a246c190805280e314fc0a6811480d73ed44b0402d80a601ac4b185471182002c480802d12b601c436886c703ba30144af406b80d6259c016805480d72304016895b00162404029854900e21b4436381dd12be38bc00589010da21b1c0ee895f0da61a7c36a86a100a61524235895d01be01ac30f84eb0a1a1924577895680e3230401689eb12b501ae36a86a103b500b601688c08037006c069406780362672016c01b12ca019c4b38bf10c3e1d74016801b001624042928fdb0d961cd436287651a2225942a480df189a23744ab895f0cca14a44b1855f0ef611ac4ae4067801624041aa8a990da21b1c526802d8ac624f2005c01b12ca14ac7bb802d12ce002c02ac68f12b5002e00d800b11c6258c0a688c112ca14ac0e68341187605c42b08c3109c6037c4ae8be508d6158c561403d80361b5c4b240338c92025a016c01b1f4a2592005c029118100266a6829b005a00f4056830b053601ac10b85f900e208fc005809b001200ca01ec29b005a11b46a6805513fa00f412f83a704de08cc03340a38d1e260a033c01b002a03d42b088cc80ab00b46a6829b015a0c2c02a8243032e360202ac02d1a9a0a6c236806b1e9a09bc6cf8213002a263a01ecd4d005a0a6c0fd826f042e36a42d2800a8067085c6f5835f006636aa016c055005a0b2c14d806b042e374c0338b0d08da09e42b0829c805b0d7c1a38245035a041c14d8d4d00d600f41038dd303fa00b42d2821c80ab01ac14d821700aa099411b80a31ced015614d8d4d00d6085c12280a3019e3a7c6eb8e7700aa07ec6d485a5047502b61228e191a8102a62a38098814f148c05b80f8804b19dc33c8024814317d4030c061012f0d9c7a7406180c23f2a044c52b1469021e098896081031a3c48a4039805e014436b8038808b38dc1fb8a728073006c46a8029805e014436b8080802f158c00b401d868e185c045826a802f00bc0288d090206005c00d802f00a2007432d837a803b006c1bd802f00a200a40ae824502060d1c2a6836715d608ac0b184d1076e056400e80c68053040c1a3866302ca03540de80c10391005e2958e030052005c00c80a108d900761228347005e01440d6836715d636e46e980a70c4609f4141801d12f608543098531044d00be00d802f1a5a02b400d802f1a5a2352017cfc1005e00e40398fa50d1e259a01cc95b005f3f040398fa50a5601144f383890ac213fc01c8d0901ca0224043868f11ae1dac027802f12a90226295812f02ae3f52043c98d0ed6231c4c1892912fa3dec06f8318807301cc01c8f8680eb394425384ff085e156a01cc073008a12b404b803880bb152c043403999fa026c2fc812b023e067c02e817700721df202ec07500ee073a025c29b16190116039838909fe012c097804519fa0222025c07300ba03944b48d09071214041af8c251f4a14ac2568afb042e347402580131b1a38fc7b5824b02260c2c4ea8a15015202c411e85f70752110c30280bd0d1e135c4cb40bd93060c9c4be40b184620682054c28703c608da02ec0731f0e017410b809b0b6217e40d04097825e33f202ec0291a0e040c060801900b9012e57d804a812313c40614081803602b2039c01b015a00da02cc01b12a5014e00d8964809f1a3c49b4045825e011471f404b9a3a02fa022c123017a066a01bc01b11a900ce331824c803b0d1c0458d408037013c0ff8045003a013c00d82c106ee0d1443380d701c60d9401b8653007a00cc09a8058808b0074027801b0aa6087c1608377050200dc16480e3055a014429b82b709b211a40c382a9040a014a00ec04f03fe0074234804a803b1a4c0408037009e145c00e8fd7008a0ab402887750326260a00ec01d009e0b7c02581cd0aa601cc140404b809e087a00ec693010200dc027801d1fae0ab4022898300a2) (ReplayFast.packedGroup 6 0x5c065809d0035000e10d829b004e09441388003048101be0398547002e0d1c29581ad0a2207a4035808b1761007603985470436086414d81a9068e091402d852b035a08940d986c1003a120c6c08311152a0a2a018c031008201cc2a380090432085c00b834700b614ac04584831aa21342018c07300b6002410b801702e2086414d8347048a00c4684801b009203bc08d85f900dd00c60048219068e08b4112866f03661b042d680c10196184c2c080311a2501be1df806e81df09b4077859e823735a4063404b9f2601ca004c0730dae3424039805b0012005c0b880510236006c0258073002e006c02d800902e2158c028811b029e053416b891905fe0192025c04d171e012c097411b8536046a0a1cc87185212cc641411b80e60d1c122805b0a56072466b828506ce01cc0a1805b068e14ac0e48cd70512055c0a18009023601446a4827482af01b475a414380e6002408d80170a56151c0a1804300d6133c0d18e02828701cc1a38f92823701cc00b834700b614ac3bc8b4280df134c0378051025e055c08d814281f312d461c40c7880e031a04ec04d01f101066838072806300c4020809d01a105de05b8bba81f32e2412d806480133424004404d80f601940c0804c804703e401140818102241a0b1c5f902c5005e696801682eb0eec039415b8e3a01ca05ec0bd173e325408d8ca0817b056c05e8123192105a603b8de7048d01c660a807119410596170816882432e7c0908b9a818b020c5cf40bb8a460cdc7b880ba812305a4170816900e6024446d80c511be00b40b2819d1b89031603980c5003505be122835f1a6606c20b2c1650ac60b920b4c8f702cb01cc623801a82c7026c51f8671033e0f04127415f8676244a0aec0df1251056e5cd8115173103de0cd8b95124203da017c02f00a1056605b800a815302a40394099813201ca0abc12f02d101960328b9682ab16fc4d5815a82a311ac5fe40bb817618342114095996e025461a4117822e328c6598115192d04d606f802c822f045c09081351921045e65081171929051e65984b51865050e1c58cee809f013c494403d807a30ca09ec3c3072d02f61f080bc826b0f7c05e412f89c602f2096c4db017904ae1eb80bc82470f5405e412187a602f208fc3cd0179046e1e580bc822f0f2405e4115878e02f2087c3c5017904361f580bc820f006409e41058b7e37e2081c3d90179040622e84ef08b103d62358072814b101c02c846b01dd020e04180bc812309dc295801b014a03d42b0845f08d602f401688df0a8a037c7bb80510c960ebc0a881d701222af207cc467017903d67d288f6814b029447340e98ef602f2071c52900e501e603985e100f2151c6b540d79b1a3da40cf867e812f066404b40d58bf200d41c140d3875e02f2066c471019a2f5412b8bdc819b095412c8cc880b3102402c80bc819301dc75a40c783d602f66e380bc818b14a44f340c3981201ca05fc0b71c4502f64be868f132e3f0c03940b19f4a01ca056c56100e5029e6e2802c812f012400d40958966329a046c55b00e5021e2a3807280cf356c11140659852060c643405d881a023202cc05900ca01740338bac804b009434240378052045c01b40718316320a037c06f1882339c0c08bac80df01bc61e8183175101be0c2818d1719019e03283cf1769019602c805d07ca0f345d7405d87d20f9c1c9405986461e0c1f583d519e9005600a800a809b06346184049864a01240bd8189186101265cf817f1711002e043804900b2266c026890d035a017400d802d00ce19d41b3832f012e192438e80e912e224b417e8d2f0fea0d241518029052634c400540599fae0122026c065036a0174033806f00521a3c4cf871d009a01644cc406f805a01bc3628d1100e227ac496407180ca161c024406f80ca017400d806716a62da408980851331019602e801b00ce266c032892d069a14fc50c814d0da21b1c03880ed169e266401481130c8a0a5a032c0491336017400d80670e3a219c4b886490696053c03280290a4a01ba032c32d00ba006c033871d12e20bf44cd814f0636266403284e3131e02841624065805a017400d82fd0a1e2534196899b029e0c6c4cc86450322044c1d8405d80ca017469e802880cb25fc04a806512e10256033805d005200b404a899b12fe029c019892c814f019c02e80291a5a24341a58525065a299429f81510da22d3c363878d02263f6c3d1894d015607e41d88e95148902564bf80670a8e1a3c4cf8753014211b411084f71f21017615a805d010f371c4bf405d805201944b882f900b90196033871d009101766e380650052019c4bf80870e3a3e944b8890d00ba079c4cc4087809225fa032cd3d12fe01244bf80671a5a243419d871d12e20d2c032836f0e221b1c5a987a3022600b405a894d15ee0182032c29100ce00b4149894d03f20d0c122826b1a1602ac302868f0f26267c31b81f100c101764bf80670a4e3eac024c68f133d00de0248028805b00dc6e388c70d1e235c62380370ac200dc01688b71b8e231c34788d71f4a22d40d288cf0b0e234c2a58f7311a211dc75680d906d21a2430f845f0a7610343c28300806701743be8095018900b66e3802d010e235a016c065118e00dc016871d118a00cc3fa40a5868230ea035c47f0906050a016c037005200b469e8d2d116a))) (q (q (ReplayFast.packedGroup 6 0x24404380310a0213d427f80151d3208041fb80f3153e12842518eb90af2285417a800702360154182820904c608e2003c0870062001a00ac0170122021c01881690139003e00b8091010e174c7688d6b00ee0272000c0170002003c00f8001002a005c0488087048e035c33f8d6b1ada070a00ac0170122021c0188089024a0abc04e800f810e0092000c01f002e01e40488087006200040448125055e027474c8ed104020fdc03680f3001e0bd4003c11f02fe30ba000c01f002e01e4048808700a200c400085bf02e201dc15783c11ed2319c6d78d6b048e0c242bc820107ee0aac2588cd502aa0052000c09d056a01e404380311d323b4410083f701e62a7c00385bb028e37ec01982c7174e36e462a859716621dbc3b68d9d0e2e07dc000803f01f1007e048803d028237ec00f8017010e01dc015403d812200f4123803d00960c3418484f5038a005c03c80870062055c66b828e807b007c00b8087013e00ae6b5857b0ade191a00fc017010e007c04f8d6b1ada070c6c6401f802e0244043801f0092009674c8ed104020fdc079866e803f005c04383c10b3e3da200bc025010e014400b8091006201040c081451545005e05680250122021c0288031008213d427f804d002e0e5400f8eb9028a0ff40978c30803f02440128dfb0056041c6c38e47003e03d473b80588057021c02880250ae202440268dfb0062010427a84ff1386049c09b814518622e24616812f07fa1004615803d025e024c023802b0416308a02cc08700620104040802d001605140bb4025804a016405680310122021c02884f509fe016c0828a150c8a3ae4339802d07f604bc062405b810e00c427f8103048e0ff409040598062009404385bf0122319c02c8031010e01f4038805b042201940c5844917dd01962248be280b712446554059804a021c01885bf18ce02441238087006216fc0b8806500fe009463382d50122014420080710ce20bb402c84dd192a3194659817b015d01660208180804b02140328059004a03d402d4025810a019404380310bf216fc2018073004a29a2039c085147e0192012c0870062016404280650bf2100c1cd8111021605c43388e7505d619843238505068a009202cc08500ca021c01885bf00e601fc2fc805880ff03d403f8a690ce501ce04280650062021c0b885bf0a0613d420280f51a8a01cc043803105a5019604380310b7e048405e85d500c902160438031012a04840488051025e021204ac031010e13fc04a8a151a42016a04ac091048e17e40528a3e80b7021c01884f50b7e2854088801f00b5023604384c7077219c200bc017190d01fe1fd807e810b0314016406b80d600b203ac1130109011e01f85c10b2a31e4518876f056a1d3c023813d09ba0142039c01d035a0d1c0b781d880d72554149898c80bf371c0ae404780d6017a021c009033d00ce0218c8680130024009c03118c5002604d80ad00d2038c0138041001200cc0a78e9900a2066c0238669046a034c0a78051012a066c0238143194204b44d2801304660304611831d05723c44066826f127d00ce03480e3004e01040a780ad08be371c028807b01a601cc016804f052200ca039c06901c6009c020814f1d32371c0288039005a013c6e3819b0286044c21889071b8a31d43684009829e3a64004406988da02b2023c11702a619ca019c3550c99004e3d5813300ae1eb42be83a1008e1f9c58d8645138202146d88d250336023411782cd00ea04a423a80510c920524034845f0026104406c803301ee023c30f80d30a7603c40804065821a048a023cd2504662c6a021cc29028612d47688201008d005e0218065002e02641fb814300e6014204cc11f1909010e0328017015203d4021839900a230a40a184b51da2011e07980068087005c04c80a90062014426e892f029a30a200bc01701c604bc032817900a2021c04680471bf6010c72381a3003219fc6418d29022a34fa00bc065025e05e400b804700a1005e03283a508da01940bc801700da391c6fd41818146269207ccdcf01f23342068c34b16e5016e0ec80d100b505fe0298975029624ca0a2c14502ca0534027417b99b61db20a8c05703e904ae2a180d31b0a2af2091cba11966048c65141218b7e35f2086c121021a04ac6504047810e015c023414f815a026c04580e308d9008e2a18022823f002c231802c821f11fc0814017821e053c08f8016829f338408a8ce4821f339c674810f19c501ce601807280bf017c039411b82a201ca081ceb300e503de07b8072814b02940394085810a01ca02ac05500e500ce0198072814302840394089811201ca030c06100e501d603a807281df3f2c03940e581ca01ca065c77d00e503067bc807281173ddc039406f9ee601ca02dce3f00e5015e29380728083152403940318a9601ca013c55d00e500762958072802f040c66f4015887e0052004c27500a1000e0398d070012086c10b80030062007401386670b020e141a380cb002e089423d402780e60d1c29581ad0cea152402b81e0802f01cc00b80cb0036016c10b817101390076039805b0012085c00b800302e20d1c02080cb00360c4436082250139000e01880090436086414d81a9068e09147eb8655003a000c03780271a8225ec0dc8228804f01cc00482191fae007410b8017068e016c2958d5100e6) (ReplayFast.packedGroup 5 0x19ca00fc05300010056034800381c6009a000c0510186371c0288fd70002007c08f800b002a000c0ba8081067600ec291804700be013401f86cb05221aec7f2803703a601ec02e85f9009215044aa867b1466019c014401581b204d4027817502d61e5c04081d3029200ec291804705fa1b2c36486c70e6a1a2c388805900de0e34018818f022604640878180800700046e380511fae013c1a6801f015a11b4005811f00861b4436a86d31a221b1c35d868b0e1e011c040802105220db402d84130296000c00a807b006e01940c7400380061a3c035401582f202b4236805100b617e409c8671027628fc1c182c700290086027834d00660b74055803d00520b3c4fb40018096002c08f8dc700a23f5c4c6801f000202b4027846d026a029c36886d50d8e1cc435d8045008202044a18003004200dc05582ce804301ec2fc829b146500066e3800b0a4210347eb898d0a8221640ba8081004a069419d802f017600fc36286cb0c0e182433d87950eca1c2439a847500b23fac1c6896b06a6019c00080290c4205440c0847902ce05843798021052a0152025c0c300a100be6e380ed13be2d4c01480750145007e6e381651b8e01447eb817d009e00e4040808b015a007c071800b067600bc0f7804a80df0cb4068405b8bf23a0a01fc03f1ee2016a032c3451f65018e7eb815b02e100b6073802c80bf05b40164025804a00b202ec0830059016e05f802c80b30174016400180020bca02ac10900590136031802c8097244c01640498ee200b2023c1dd005901165ab802c80872a64016404191ba00b201fc79f005900f605c802c807702dc016403781f600b2019c0fd005900c6075802c804f00040134021805a036c0f282a7005a036c06e80ff004202cc02e402f805a002c29180b71252047c02f802f131a0d540af402f805a10342a18fd702b601444b58abd02561b540508770805709fc016402582b20202011c03702c9007e02281be802f026c06a401580920f0470683ab018d003e03780019b8e00040188041009d000601680df010e00040178041001e263448a834d065a27ac48986d10daa344400586c70d421c3c00b806b12aa02d44e58023002a269200bc041010e00040178915048a2d4c3d180ab002e2c5c1228041010e00040178915131a0cb40288029023a00ec14d801512f203a430f808e802f021c000802f008224543d180ab16a62634196805105220db469c811d002a034c0468c82801f003c016401581ea06da007c0df06aa2a6436a86a10da61a7c00080ad08be021c0288533000e034c07484570d0213c426281490085001e07281628003003c000801700f2)) (q (ReplayFast.packedGroup 3 0x5405080ef0c4600d40588009002a03bc13d85b101de09f4002815b0006000400d84dd001e38d400f8007005624ba004c0ef0c46018400a80a1000619cc0b98239002e190c141801b028237ec003c0cb00c500160028007000212b406483c1161d001e0308005000212b42b78e631ad601b400180070072033c0168b9e800f000c00084ad0ade35ac036800d0032003c058813f012d001600a8009000e02c4030815b1b8e0004256800f0196004c0708011000a2c0c0118c1880130024012801501420084063402580c6026c00a400982b6000c6188009003e006a004c0150142008400480c68043005403085b30142) (ReplayFast.packedGroup 1 0x1380050006371c000801d0a26015c00580810302069400380450015001e09886c4800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24011 : (runProg 6 (evenMask 217) (s24011,get4 s24011 0) p24011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h72 h80 h84 h87 h92 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4176 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z924 84),Z6070,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1863,Z7099,Z1863,Z1863⟩,(R u113 Z2719 113)⟩,⟨⟨Z152,(R (R Z4607 u56 56) u120 120),Z152,Z152⟩,⟨(R u87 Z1192 87),Z6280,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z2116 109),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z379 u16 16),(R (R Z5123 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6460,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2319 109),Z3581⟩,⟨⟨Z573,Z5733,Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2515 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z980 87),(R Z6126 u92 92),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1946,(R (R Z7200 u16 16) u80 80),Z1946,Z1946⟩,(R u39 Z2804 39)⟩,⟨⟨(R u1 Z195 1),Z4706,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1238 84),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2183 u108 108),(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3335⟩,⟨⟨Z488,Z5253,Z488,Z488⟩,⟨(R u93 Z1496 93),(R Z6510 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u62 (R u45 Z2337 45) 62),Z3639⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z5839 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1756,(R (R Z6787 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2531 49),(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4466,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z6182,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1974,(R Z7363 u108 108),Z1974,Z1974⟩,(R u124 Z2986 124)⟩,⟨⟨Z281,(R (R (R Z4834 u56 56) u72 72) u120 120),Z281,Z281⟩,⟨Z1330,Z6368,Z1330,Z1330⟩,⟨Z2212,(R (R Z7484 u16 16) u80 80),Z2212,Z2212⟩,Z3433⟩,⟨⟨Z508,(R (R Z5450 u56 56) u120 120),Z508,Z508⟩,⟨(R u93 Z1529 93),Z6552,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3708⟩,⟨⟨Z714,Z5974,Z714,Z714⟩,⟨(R Z1817 u103 103),(R (R Z6934 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2578 49),(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4550,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1134,Z6222,Z1134,Z1134⟩,⟨(R u39 Z2032 39),(R (R Z7414 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u87 Z340 87),(R (R Z4962 u56 56) u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1383,(R Z6422 u108 108),Z1383,Z1383⟩,⟨Z2249,(R Z7689 u92 92),Z2249,Z2249⟩,Z3495⟩,⟨⟨Z546,(R (R Z5634 u56 56) u120 120),Z546,Z546⟩,⟨(R u93 Z1591 93),Z6596,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3759⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6018,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z7018 u108 108),Z1833,Z1833⟩,(R u113 Z2617 113),(R (R Z4108 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4206,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,Z6082,Z929,Z929⟩,⟨(R Z1869 u108 108),Z7150,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u62 Z2751 62)⟩,⟨⟨(R Z165 u20 20),(R (R Z4658 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1197 87),(R (R Z6296 u16 16) u80 80),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2138,(R (R (R Z7438 u16 16) u80 80) u92 92),Z2138,Z2138⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z441 65),Z5147,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z6470,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2323 109),Z3591⟩,⟨⟨Z580,(R (R Z5739 u56 56) u120 120),Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6764 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2519 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4342,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1021 84),Z6138,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1957,(R (R (R Z7296 u16 16) u80 80) u92 92),Z1957,Z1957⟩,(R u49 Z2895 49)⟩,⟨⟨Z244,(R Z4733 u72 72),Z244,Z244⟩,⟨(R u93 Z1281 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R (R Z7459 u16 16) u80 80),Z2187,Z2187⟩,Z3353⟩,⟨⟨Z495,(R (R Z5264 u56 56) u120 120),Z495,Z495⟩,⟨(R u29 Z1501 29),(R Z6522 u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2357 109),Z3647⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5859 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1762,(R Z6830 u92 92),Z1762,Z1762⟩,(R u113 Z2551 113),(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4499 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R Z6192 u92 92),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1984 39),(R (R Z7401 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2999⟩,⟨⟨Z292,(R Z4858 u72 72),Z292,Z292⟩,⟨(R Z1354 u92 92),Z6386,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2233,Z7534,Z2233,Z2233⟩,Z3454⟩,⟨⟨Z512,Z5474,Z512,Z512⟩,⟨(R Z1552 u126 126),Z6564,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u109 Z2411 109),Z3718⟩,⟨⟨(R Z721 u80 80),(R Z5988 u92 92),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1821,(R (R Z6938 u16 16) u80 80),Z1821,Z1821⟩,(R u49 Z2589 49),Z4055⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4568,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z6242,Z1140,Z1140⟩,⟨(R u39 Z2039 39),(R (R Z7418 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3080 124)⟩,⟨⟨Z356,Z5007,Z356,Z356⟩,⟨Z1402,Z6432,Z1402,Z1402⟩,⟨(R Z2266 u60 60),(R (R Z7705 u92 92) u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3501⟩,⟨⟨Z555,Z5658,Z555,Z555⟩,⟨(R u93 Z1595 93),Z6614,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2494 49),Z3773⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6036,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R Z7068 u16 16) u80 80),Z1837,Z1837⟩,(R (R Z2651 u20 20) u56 56),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4219,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z6102,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u109 Z1906 109),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2779⟩,⟨⟨Z176,(R (R Z4678 u56 56) u120 120),Z176,Z176⟩,⟨Z1201,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1201,Z1201⟩,⟨Z2152,(R (R Z7444 u16 16) u80 80),Z2152,Z2152⟩,(R u64 Z3274 64)⟩,⟨⟨Z455,(R (R Z5179 u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1488 93),Z6484,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2328 109),Z3615⟩,⟨⟨(R Z588 u16 16),(R (R Z5770 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1730,(R (R Z6779 u16 16) u80 80),Z1730,Z1730⟩,(R u49 Z2523 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1028 84),Z6154,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1964,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1964,Z1964⟩,(R u113 Z2934 113)⟩,⟨⟨Z259,(R Z4753 u72 72),Z259,Z259⟩,⟨(R u93 Z1293 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,(R (R Z7466 u16 16) u80 80),Z2197,Z2197⟩,Z3373⟩,⟨⟨Z499,Z5298,Z499,Z499⟩,⟨(R u29 Z1505 29),Z6534,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2364 109),Z3672⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5894 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1782 39),(R Z6856 u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u113 Z2555 113),(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4518,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z6202,Z1102,Z1102⟩,⟨(R u39 Z1994 39),(R (R Z7405 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R Z3024 u60 60)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4885 u56 56) u72 72) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1358,(R Z6406 u92 92),Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R Z7590 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3462⟩,⟨⟨Z531,(R (R Z5495 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1565 29),(R Z6576 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2424 109),Z3729⟩,⟨⟨(R Z746 u16 16),Z5996,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1825,(R (R Z6943 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2603 113),Z4078⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4576 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,Z6256,Z1145,Z1145⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7424 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩,⟨⟨Z365,Z5042,Z365,Z365⟩,⟨(R Z1408 u92 92),Z6440,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2306 45),(R Z7752 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3525⟩,⟨⟨Z561,(R (R Z5676 u56 56) u120 120),Z561,Z561⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z6636 u108 108),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2507 113),Z3797⟩,⟨⟨(R Z904 u20 20),(R (R Z6044 u16 16) u80 80),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1847,(R (R Z7072 u16 16) u80 80),Z1847,Z1847⟩,(R u124 Z2662 124),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4239 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z6110 u16 16) u80 80),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1937,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1937,Z1937⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u84 Z183 84),(R (R Z4693 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R Z6314 u16 16) u80 80),(R (R (R Z1226 u20 20) u23 23) u56 56),(R (R (R Z1226 u20 20) u23 23) u56 56)⟩,⟨Z2159,(R (R Z7448 u16 16) u80 80),Z2159,Z2159⟩,Z3325⟩,⟨⟨Z472,Z5235,Z472,Z472⟩,⟨(R u93 Z1492 93),(R Z6500 u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2333 45),Z3620⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5798 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1749,(R (R Z6783 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2527 49),(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4434,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z6172,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1970,Z7322,Z1970,Z1970⟩,(R u62 Z2965 62)⟩,⟨⟨Z263,(R Z4800 u72 72),Z263,Z263⟩,⟨Z1322,Z6354,Z1322,Z1322⟩,⟨Z2207,(R (R (R Z7472 u16 16) u80 80) u108 108),Z2207,Z2207⟩,Z3393⟩,⟨⟨Z504,Z5434,Z504,Z504⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6544 u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u45 Z2386 45),Z3680⟩,⟨⟨(R Z693 u16 16),Z5962,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1812 u103 103),(R (R Z6902 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2574,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4537 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,Z6210,Z1111,Z1111⟩,⟨(R u39 Z2000 39),(R (R Z7409 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 Z3030 124)⟩,⟨⟨Z300,Z4906,Z300,Z300⟩,⟨Z1368,Z6414,Z1368,Z1368⟩,⟨Z2243,Z7655,Z2243,Z2243⟩,Z3467⟩,⟨⟨Z542,Z5603,Z542,Z542⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6584,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,(R (R Z2482 u108 108) u128 128),Z3738⟩,⟨⟨(R Z771 u80 80),Z6008,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1829,Z6973,Z1829,Z1829⟩,(R u113 Z2613 113),Z4094⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4594,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1180 87),(R Z6268 u108 108),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z2089 45),(R (R Z7428 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z374 u16 16),(R (R Z5069 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1414,(R Z6452 u92 92),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z7797 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3566⟩,⟨⟨Z565,(R (R Z5704 u56 56) u120 120),Z565,Z565⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z6654,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,(R u113 Z2511 113),Z3830⟩,⟨⟨(R u84 Z920 84),(R Z6058 u92 92),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1854,(R (R Z7076 u16 16) u80 80),Z1854,Z1854⟩,(R u124 (R u84 Z2674 84) 124),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4187,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z925 84),(R Z6074 u108 108),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1865 u108 108),Z7110,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2731⟩,⟨⟨Z159,(R (R Z4608 u56 56) u120 120),Z159,Z159⟩,⟨(R u87 Z1193 87),Z6284,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2122 109),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u1 Z408 1),(R (R Z5134 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6462,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 Z2320 109),Z3582⟩,⟨⟨Z574,(R (R Z5734 u56 56) u120 120),Z574,Z574⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6716 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2516 113),Z3857⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),(R Z6128 u92 92),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1948,(R (R Z7293 u16 16) u80 80),Z1948,Z1948⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z221 65),(R (R Z4718 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z6326 u16 16) u80 80),Z1254,Z1254⟩,⟨(R Z2184 u108 108),(R (R Z7455 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3339⟩,⟨⟨Z489,(R (R Z5254 u56 56) u120 120),Z489,Z489⟩,⟨(R u93 Z1497 93),(R Z6512 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2338 45),Z3641⟩,⟨⟨Z618,(R (R Z5843 u56 56) u120 120),Z618,Z618⟩,⟨Z1759,(R (R Z6788 u16 16) u80 80),Z1759,Z1759⟩,(R u49 Z2532 49),(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4475,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),Z6184,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1975,(R (R Z7398 u16 16) u80 80),Z1975,Z1975⟩,(R u124 Z2987 124)⟩,⟨⟨Z282,(R Z4839 u72 72),Z282,Z282⟩,⟨Z1341,(R Z6374 u108 108),Z1341,Z1341⟩,⟨Z2214,(R (R Z7486 u16 16) u80 80),Z2214,Z2214⟩,Z3434⟩,⟨⟨Z509,(R (R Z5460 u56 56) u120 120),Z509,Z509⟩,⟨(R u93 Z1531 93),Z6554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3710⟩,⟨⟨(R Z718 u80 80),Z5978,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1818,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1818,Z1818⟩,(R u49 Z2579 49),Z4050⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4551,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,Z6228,Z1137,Z1137⟩,⟨(R u39 Z2034 39),(R (R Z7415 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u87 Z343 87),(R (R Z4987 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1384,(R Z6424 u108 108),Z1384,Z1384⟩,⟨Z2251,(R (R Z7690 u92 92) u108 108),Z2251,Z2251⟩,Z3496⟩,⟨⟨Z547,(R (R Z5639 u56 56) u120 120),Z547,Z547⟩,⟨(R u93 Z1592 93),(R Z6602 u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3760⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6024,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1834,(R (R Z7038 u16 16) u80 80),Z1834,Z1834⟩,Z2628,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4207,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z6086,Z934,Z934⟩,⟨(R Z1870 u108 108),(R Z7154 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 Z2752 62)⟩,⟨⟨(R Z166 u20 20),(R (R Z4659 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 Z1198 87),(R (R Z6298 u16 16) u80 80),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2144,(R (R (R Z7439 u16 16) u80 80) u92 92),Z2144,Z2144⟩,Z3263⟩,⟨⟨(R u65 Z446 65),(R (R Z5153 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z6472,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2324 109),Z3595⟩,⟨⟨Z581,(R (R Z5743 u56 56) u120 120),Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6766,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2520 113),Z3873⟩⟩,⟨⟨⟨Z35,Z4347,Z35,Z35⟩,⟨(R u84 Z1022 84),(R Z6142 u108 108),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1960,(R (R Z7297 u16 16) u80 80),Z1960,Z1960⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,(R Z4736 u72 72),Z247,Z247⟩,⟨(R u93 Z1286 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u108 108),(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3355⟩,⟨⟨Z496,(R (R Z5273 u56 56) u120 120),Z496,Z496⟩,⟨(R u29 Z1502 29),(R Z6524 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2359 109),Z3649⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1763,Z6848,Z1763,Z1763⟩,(R u113 Z2552 113),(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4511,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z6194,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u39 Z1987 39),(R (R Z7402 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3018⟩,⟨⟨Z293,(R Z4859 u72 72),Z293,Z293⟩,⟨(R Z1355 u92 92),Z6390,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2235,(R Z7548 u108 108),Z2235,Z2235⟩,Z3455⟩,⟨⟨Z518,Z5475,Z518,Z518⟩,⟨(R u29 Z1554 29),Z6570,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2412 109),Z3719⟩,⟨⟨Z722,Z5990,Z722,Z722⟩,⟨Z1822,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1822,Z1822⟩,(R u49 Z2590 49),Z4062⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,Z6244,Z1142,Z1142⟩,⟨Z2067,(R (R Z7419 u16 16) u80 80),Z2067,Z2067⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨Z359,(R (R Z5008 u56 56) u120 120),Z359,Z359⟩,⟨Z1405,Z6434,Z1405,Z1405⟩,⟨(R Z2267 u60 60),(R (R Z7713 u92 92) u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3503⟩,⟨⟨Z557,(R (R Z5659 u56 56) u120 120),Z557,Z557⟩,⟨Z1606,Z6618,Z1606,Z1606⟩,(R u49 Z2496 49),Z3774⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6038,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,(R (R Z7069 u16 16) u80 80),Z1838,Z1838⟩,(R (R Z2652 u20 20) u60 60),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z6104,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1920 u103 103),(R (R Z7192 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u84 Z177 84),(R (R Z4679 u56 56) u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1215,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1215,Z1215⟩,⟨Z2156,(R (R Z7445 u16 16) u80 80),Z2156,Z2156⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z459,(R (R Z5183 u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1489 93),(R Z6494 u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2329,Z3616⟩,⟨⟨(R Z590 u16 16),(R (R Z5775 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1733,(R (R Z6780 u16 16) u80 80),Z1733,Z1733⟩,(R u49 Z2524 49),Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4426,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1031 84),Z6156,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1966,(R (R Z7301 u16 16) u80 80),Z1966,Z1966⟩,(R u113 Z2939 113)⟩,⟨⟨Z260,(R Z4758 u72 72),Z260,Z260⟩,⟨Z1304,(R (R Z6342 u16 16) u80 80),Z1304,Z1304⟩,⟨Z2198,(R (R (R Z7468 u16 16) u80 80) u108 108),Z2198,Z2198⟩,Z3375⟩,⟨⟨Z501,(R (R Z5299 u56 56) u120 120),Z501,Z501⟩,⟨(R u29 Z1506 29),Z6536,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2382,Z3674⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5902,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1783 39),Z6857,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2556 113),(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z6204,Z1105,Z1105⟩,⟨(R u39 Z1996 39),(R (R Z7406 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4890 u56 56) u72 72) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1359 u92 92),(R Z6408 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2239 u108 108),(R Z7635 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3463⟩,⟨⟨Z536,(R (R Z5499 u56 56) u120 120),Z536,Z536⟩,⟨(R u29 Z1566 29),Z6578,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2435,Z3733⟩,⟨⟨(R Z747 u16 16),Z5998,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1826,(R (R Z6944 u16 16) u80 80),Z1826,Z1826⟩,(R u113 Z2604 113),Z4083⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4586,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z6258,Z1146,Z1146⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7425 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩,⟨⟨Z366,(R (R Z5043 u56 56) u120 120),Z366,Z366⟩,⟨(R Z1409 u92 92),Z6442,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7769 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3546⟩,⟨⟨Z562,(R (R Z5689 u56 56) u120 120),Z562,Z562⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z6638 u108 108),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,(R u113 Z2508 113),Z3799⟩,⟨⟨(R Z905 u20 20),Z6046,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1848,(R (R Z7073 u16 16) u80 80),Z1848,Z1848⟩,(R u124 (R u84 Z2663 84) 124),Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4240 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 (R u84 Z969 84) 87),Z6114,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1940,(R (R Z7196 u16 16) u80 80),Z1940,Z1940⟩,(R Z2785 u126 126)⟩,⟨⟨(R u84 Z187 84),(R (R Z4694 u56 56) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (R Z6316 u16 16) u80 80),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2170,(R (R Z7450 u16 16) u80 80),Z2170,Z2170⟩,Z3327⟩,⟨⟨Z475,(R (R Z5243 u56 56) u120 120),Z475,Z475⟩,⟨(R u93 Z1493 93),(R Z6502 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2334 45),Z3632⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5803 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1750,(R (R Z6784 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2528 49),(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4442,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1038 84),(R (R Z6174 u16 16) u80 80),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1971,Z7323,Z1971,Z1971⟩,(R Z2970 u60 60)⟩,⟨⟨Z267,(R Z4803 u72 72),Z267,Z267⟩,⟨Z1323,(R Z6358 u92 92),Z1323,Z1323⟩,⟨Z2209,(R (R Z7477 u16 16) u80 80),Z2209,Z2209⟩,Z3395⟩,⟨⟨Z505,Z5436,Z505,Z505⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6546,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u45 (R u39 Z2393 39) 45),Z3682⟩,⟨⟨(R Z694 u16 16),Z5968,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1813 u103 103),(R (R Z6917 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2575,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4538 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z6212,Z1114,Z1114⟩,⟨(R u39 Z2001 39),(R (R Z7411 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u39 Z304 39),(R (R Z4917 u56 56) u120 120),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1369,Z6416,Z1369,Z1369⟩,⟨Z2244,Z7665,Z2244,Z2244⟩,Z3488⟩,⟨⟨Z543,(R (R Z5604 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1582 93),Z6586,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2483 u80 80) u108 108),Z3741⟩,⟨⟨(R Z773 u80 80),Z6010,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1830,(R Z6987 u92 92),Z1830,Z1830⟩,(R u113 Z2614 113),Z4098⟩⟩,⟨⟨⟨Z141,Z4595,Z141,Z141⟩,⟨(R u87 Z1181 87),Z6272,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z2095 45),(R (R Z7429 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨(R Z375 u16 16),Z5089,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1416,Z6454,Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R Z7819 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3572⟩,⟨⟨Z567,Z5712,Z567,Z567⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z6664,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,(R u113 Z2512 113),Z3843⟩,⟨⟨(R u84 Z921 84),(R Z6060 u92 92),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1856,(R (R Z7077 u16 16) u80 80),Z1856,Z1856⟩,(R u49 Z2694 49),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4202,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R Z6076 u108 108),Z926,Z926⟩,⟨(R Z1866 u108 108),(R Z7120 u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2734⟩,⟨⟨(R Z162 u20 20),Z4619,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1195 87),Z6288,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2133,(R (R (R Z7436 u16 16) u80 80) u92 92),Z2133,Z2133⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z434 65),Z5143,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z6466 u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2321 109),Z3585⟩,⟨⟨Z575,Z5737,Z575,Z575⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6729,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2517 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1018 84),Z6130,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1951,(R (R Z7294 u16 16) u80 80),Z1951,Z1951⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z4719 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u108 108),(R (R Z7456 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3351⟩,⟨⟨Z491,Z5257,Z491,Z491⟩,⟨(R u93 Z1498 93),(R Z6516 u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u62 (R u45 Z2339 45) 62),Z3642⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5849 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1760,(R (R Z6791 u16 16) u80 80),Z1760,Z1760⟩,(R u113 Z2549 113),(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4476,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z6186,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1976,(R (R Z7399 u16 16) u80 80),Z1976,Z1976⟩,(R u124 Z2988 124)⟩,⟨⟨Z290,(R (R (R Z4845 u56 56) u72 72) u120 120),Z290,Z290⟩,⟨Z1352,Z6378,Z1352,Z1352⟩,⟨Z2215,Z7503,Z2215,Z2215⟩,Z3451⟩,⟨⟨Z510,Z5464,Z510,Z510⟩,⟨(R u93 Z1532 93),Z6558,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2398 45),Z3715⟩,⟨⟨(R Z719 u80 80),Z5980,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1819,(R (R Z6936 u16 16) u80 80),Z1819,Z1819⟩,(R u49 Z2587 49),Z4051⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4555,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,(R (R Z6234 u16 16) u80 80),Z1138,Z1138⟩,⟨(R u39 Z2035 39),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3044⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4996,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1385,Z6426,Z1385,Z1385⟩,⟨Z2255,(R Z7697 u92 92),Z2255,Z2255⟩,Z3498⟩,⟨⟨Z548,(R (R Z5643 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 (R u87 Z1593 87) 93),(R Z6604 u108 108),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,(R u49 Z2490 49),Z3763⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6030,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1835,(R (R Z7053 u16 16) u80 80),Z1835,Z1835⟩,(R (R Z2649 u56 56) u60 60),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4210,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z6092,Z936,Z936⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u62 Z2754 62)⟩,⟨⟨(R Z167 u20 20),(R (R Z4660 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u87 Z1199 87),(R (R Z6300 u16 16) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2150,(R (R (R Z7441 u16 16) u80 80) u92 92),Z2150,Z2150⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5161 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z6474,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2325 109),Z3613⟩,⟨⟨Z585,(R (R Z5749 u56 56) u120 120),Z585,Z585⟩,⟨Z1712,Z6770,Z1712,Z1712⟩,(R u113 Z2521 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4354 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),(R Z6144 u108 108),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1962,(R (R Z7298 u16 16) u80 80),Z1962,Z1962⟩,(R u113 Z2928 113)⟩,⟨⟨Z251,(R Z4741 u72 72),Z251,Z251⟩,⟨(R u93 Z1287 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R Z7462 u16 16) u80 80),Z2189,Z2189⟩,Z3357⟩,⟨⟨Z497,(R (R Z5281 u56 56) u120 120),Z497,Z497⟩,⟨(R u29 Z1503 29),(R Z6526 u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2360 109),Z3656⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5886,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1765,(R Z6849 u108 108),Z1765,Z1765⟩,(R u113 Z2553 113),(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4514,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z6198,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u39 Z1989 39),(R (R Z7403 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z294 u72 72),(R Z4871 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1356 u92 92),Z6394,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2236 u108 108),Z7570,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3458⟩,⟨⟨Z519,(R (R Z5477 u56 56) u120 120),Z519,Z519⟩,⟨(R u29 Z1556 29),Z6572,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2420 109),Z3721⟩,⟨⟨Z724,Z5992,Z724,Z724⟩,⟨Z1823,(R (R Z6940 u16 16) u80 80),Z1823,Z1823⟩,(R u49 Z2591 49),Z4070⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4574 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1143,(R Z6250 u92 92),Z1143,Z1143⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7421 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩,⟨⟨Z360,(R (R Z5025 u56 56) u120 120),Z360,Z360⟩,⟨Z1406,Z6436,Z1406,Z1406⟩,⟨(R Z2268 u60 60),(R (R Z7714 u92 92) u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3505⟩,⟨⟨Z559,Z5666,Z559,Z559⟩,⟨(R u64 Z1624 64),(R Z6630 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u49 Z2505 49),Z3793⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6040,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,(R (R Z7070 u16 16) u80 80),Z1840,Z1840⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z960 u20 20),Z6106,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1924,(R (R Z7193 u16 16) u80 80),Z1924,Z1924⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u84 Z181 84),(R (R Z4680 u56 56) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R Z6310 u16 16) u80 80),(R (R (R Z1223 u20 20) u23 23) u56 56),(R (R (R Z1223 u20 20) u23 23) u56 56)⟩,⟨Z2157,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2157,Z2157⟩,Z3317⟩,⟨⟨Z460,(R (R Z5189 u56 56) u120 120),Z460,Z460⟩,⟨(R u93 Z1490 93),(R Z6496 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2331 45),Z3617⟩,⟨⟨(R Z591 u16 16),(R (R Z5779 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1735,(R (R Z6781 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2525 49),Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4431,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1034 84),Z6162,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1968,(R (R Z7304 u16 16) u80 80),Z1968,Z1968⟩,Z2942⟩,⟨⟨Z261,(R (R (R Z4764 u56 56) u72 72) u120 120),Z261,Z261⟩,⟨Z1307,(R (R Z6344 u16 16) u80 80),Z1307,Z1307⟩,⟨Z2199,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2199,Z2199⟩,Z3378⟩,⟨⟨Z502,(R (R Z5303 u56 56) u120 120),Z502,Z502⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6538,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u45 Z2383 45),Z3675⟩,⟨⟨Z671,Z5942,Z671,Z671⟩,⟨Z1789,(R Z6863 u108 108),Z1789,Z1789⟩,(R u113 Z2557 113),(R Z4016 u72 72)⟩⟩,⟨⟨⟨Z88,Z4534,Z88,Z88⟩,⟨Z1107,(R Z6206 u108 108),Z1107,Z1107⟩,⟨(R u39 Z1998 39),(R (R Z7407 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z3028 124)⟩,⟨⟨Z298,(R (R (R Z4894 u56 56) u72 72) u120 120),Z298,Z298⟩,⟨Z1360,Z6410,Z1360,Z1360⟩,⟨(R Z2240 u108 108),(R Z7638 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3464⟩,⟨⟨Z539,(R (R Z5505 u56 56) u120 120),Z539,Z539⟩,⟨(R u29 Z1569 29),Z6580,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u64 Z2452 64),Z3735⟩,⟨⟨(R Z748 u16 16),(R Z6002 u108 108),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1827,Z6950,Z1827,Z1827⟩,(R u113 Z2605 113),Z4086⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4587,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1147,Z6260,Z1147,Z1147⟩,⟨Z2083,(R (R Z7426 u16 16) u80 80),Z2083,Z2083⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z369,(R (R Z5047 u56 56) u120 120),Z369,Z369⟩,⟨(R Z1410 u92 92),Z6444,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2313 109),Z7770,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3547⟩,⟨⟨Z563,(R (R Z5694 u56 56) u120 120),Z563,Z563⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z6642 u108 108),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,(R u113 Z2509 113),Z3800⟩,⟨⟨(R Z906 u20 20),Z6052,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1850,(R (R Z7074 u16 16) u80 80),Z1850,Z1850⟩,(R u124 Z2668 124),Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4250,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z970 84),Z6120,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1943,(R (R Z7197 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R Z189 u72 72),(R (R Z4695 u56 56) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1229 87),(R (R Z6318 u16 16) u80 80),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2179,(R (R Z7451 u16 16) u80 80),Z2179,Z2179⟩,Z3328⟩,⟨⟨Z478,Z5247,Z478,Z478⟩,⟨(R u93 Z1494 93),(R (R Z6506 u92 92) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u62 (R u45 Z2335 45) 62),Z3633⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5807 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1754,(R (R Z6785 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2529 49),(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4447,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z6176 u16 16) u80 80),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1972,(R Z7344 u92 92),Z1972,Z1972⟩,(R u124 Z2975 124)⟩,⟨⟨Z268,(R Z4804 u72 72),Z268,Z268⟩,⟨Z1327,Z6362,Z1327,Z1327⟩,⟨Z2210,(R (R Z7480 u16 16) u80 80),Z2210,Z2210⟩,Z3422⟩,⟨⟨Z506,(R (R Z5439 u56 56) u120 120),Z506,Z506⟩,⟨(R u93 Z1527 93),Z6548,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2394 45),Z3684⟩,⟨⟨(R Z695 u16 16),(R (R Z5970 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1814 u103 103),(R (R Z6932 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2576 49),(R (R (R Z4035 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4539 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,Z6218,Z1128,Z1128⟩,⟨(R u39 Z2002 39),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u39 Z307 39),Z4932,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1370,Z6418,Z1370,Z1370⟩,⟨Z2246,(R Z7669 u108 108),Z2246,Z2246⟩,Z3489⟩,⟨⟨Z544,(R (R Z5613 u56 56) u120 120),Z544,Z544⟩,⟨(R u93 Z1583 93),Z6588,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3756⟩,⟨⟨(R Z774 u80 80),Z6012,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1831,Z7004,Z1831,Z1831⟩,(R u113 Z2615 113),(R (R Z4106 u56 56) u120 120)⟩⟩,⟨⟨⟨Z146,Z4599,Z146,Z146⟩,⟨(R u87 Z1184 87),Z6276,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z2096 45),(R (R Z7430 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R Z377 u16 16),Z5093,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1419,Z6456,Z1419,Z1419⟩,(R u109 Z2317 109),Z3575⟩,⟨⟨Z568,(R (R Z5713 u56 56) u120 120),Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6668,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2513 113),Z3850⟩,⟨⟨(R u84 Z922 84),Z6062,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1857,(R (R Z7078 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2708 113),(R (R Z4174 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4203,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,Z6078,Z927,Z927⟩,⟨(R Z1868 u108 108),(R (R Z7121 u92 92) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u62 Z2742 62)⟩,⟨⟨(R Z164 u20 20),Z4651,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1196 87),(R (R Z6294 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2136,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z2136,Z2136⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5144 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6468 u108 108),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2322 109),Z3589⟩,⟨⟨Z579,Z5738,Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6749 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2518 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4336,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),Z6134,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1954,(R (R Z7295 u16 16) u80 80),Z1954,Z1954⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z4720 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1266 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2186 u108 108),(R (R Z7458 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3352⟩,⟨⟨Z492,Z5263,Z492,Z492⟩,⟨(R u93 Z1499 93),(R Z6518 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2356 109),Z3644⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5853 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1761,Z6809,Z1761,Z1761⟩,(R u113 Z2550 113),(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4498 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R Z6190 u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1983 39),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2997 u126 126)⟩,⟨⟨Z291,(R (R (R Z4855 u56 56) u72 72) u120 120),Z291,Z291⟩,⟨Z1353,Z6382,Z1353,Z1353⟩,⟨Z2232,(R (R Z7515 u92 92) u108 108),Z2232,Z2232⟩,Z3452⟩,⟨⟨Z511,(R (R Z5469 u56 56) u120 120),Z511,Z511⟩,⟨(R u93 Z1534 93),Z6562,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2409 109),Z3716⟩,⟨⟨(R Z720 u80 80),Z5984,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1820,(R (R Z6937 u16 16) u80 80),Z1820,Z1820⟩,(R u49 Z2588 49),Z4054⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z6238,Z1139,Z1139⟩,⟨(R u39 Z2037 39),(R (R Z7417 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3051⟩,⟨⟨Z354,(R (R Z4998 u56 56) u120 120),Z354,Z354⟩,⟨Z1386,Z6428,Z1386,Z1386⟩,⟨Z2257,(R (R Z7698 u92 92) u108 108),Z2257,Z2257⟩,Z3500⟩,⟨⟨Z550,(R (R Z5649 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 (R u87 Z1594 87) 93),Z6606,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,(R u49 Z2492 49),Z3767⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6034,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1836,(R Z7061 u108 108),Z1836,Z1836⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4215,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z6096,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z1905 109),(R (R Z7189 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2770⟩,⟨⟨(R u84 Z175 84),Z4671,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1200 87),(R (R Z6302 u16 16) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2151,(R (R (R Z7442 u16 16) u80 80) u92 92),Z2151,Z2151⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u65 Z452 65),(R (R Z5174 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1487 93),Z6478,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2326 109),Z3614⟩,⟨⟨(R Z586 u16 16),(R (R Z5757 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1729,(R Z6772 u108 108),Z1729,Z1729⟩,Z2522,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4356 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1027 84),Z6146,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1963,(R (R Z7299 u16 16) u80 80),Z1963,Z1963⟩,(R u113 Z2933 113)⟩,⟨⟨Z256,(R (R (R Z4747 u56 56) u72 72) u120 120),Z256,Z256⟩,⟨(R u93 Z1292 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2194,(R (R Z7463 u16 16) u80 80),Z2194,Z2194⟩,Z3359⟩,⟨⟨Z498,(R (R Z5294 u56 56) u120 120),Z498,Z498⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6528 u92 92),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u109 Z2362 109),Z3671⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5890,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u39 Z1770 39),Z6850,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2554 113),(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4516,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z6200,Z1095,Z1095⟩,⟨(R u39 Z1990 39),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4872 u56 56) u72 72) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1357 u92 92),Z6402,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2237 u108 108),(R (R Z7581 u92 92) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3460⟩,⟨⟨Z522,(R (R Z5490 u56 56) u120 120),Z522,Z522⟩,⟨(R u29 Z1557 29),(R Z6574 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2421 109),Z3722⟩,⟨⟨(R Z745 u16 16),Z5994,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1824,(R (R Z6941 u16 16) u80 80),Z1824,Z1824⟩,(R u113 Z2602 113),Z4074⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4575 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1144,(R Z6252 u92 92),Z1144,Z1144⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z7423 u16 16) u80 80) u92 92),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z363,(R (R Z5038 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1407 u92 92),Z6438,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2303 45),(R Z7734 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3506⟩,⟨⟨Z560,(R (R Z5668 u56 56) u120 120),Z560,Z560⟩,⟨(R Z1627 u16 16),(R Z6632 u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2506 113),Z3794⟩,⟨⟨Z883,(R (R Z6042 u16 16) u80 80),Z883,Z883⟩,⟨Z1845,(R (R (R Z7071 u16 16) u80 80) u92 92),Z1845,Z1845⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4238 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 (R u84 Z967 84) 87),Z6108,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1936,(R (R Z7194 u16 16) u80 80),Z1936,Z1936⟩,(R Z2783 u120 120)⟩,⟨⟨Z182,Z4691,Z182,Z182⟩,⟨(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R Z6312 u16 16) u80 80),(R (R (R Z1224 u20 20) u23 23) u56 56),(R (R (R Z1224 u20 20) u23 23) u56 56)⟩,⟨Z2158,(R (R Z7447 u16 16) u80 80),Z2158,Z2158⟩,Z3324⟩,⟨⟨Z471,(R (R Z5218 u56 56) u120 120),Z471,Z471⟩,⟨(R u93 Z1491 93),(R Z6498 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u62 (R u45 Z2332 45) 62),Z3619⟩,⟨⟨Z593,(R (R Z5785 u56 56) u120 120),Z593,Z593⟩,⟨Z1736,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1736,Z1736⟩,(R u49 Z2526 49),Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z6170,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1969,(R (R Z7305 u16 16) u80 80),Z1969,Z1969⟩,Z2946⟩,⟨⟨Z262,(R (R (R Z4780 u56 56) u72 72) u120 120),Z262,Z262⟩,⟨Z1321,Z6350,Z1321,Z1321⟩,⟨Z2204,(R (R (R Z7471 u16 16) u80 80) u108 108),Z2204,Z2204⟩,Z3392⟩,⟨⟨Z503,(R (R Z5309 u56 56) u120 120),Z503,Z503⟩,⟨(R u29 Z1508 29),(R Z6542 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3679⟩,⟨⟨(R Z692 u16 16),Z5954,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1800,(R Z6867 u108 108),Z1800,Z1800⟩,(R u113 Z2558 113),(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4536,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z6208 u108 108),Z1108,Z1108⟩,⟨(R u39 Z1999 39),(R (R Z7408 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1365,Z6412,Z1365,Z1365⟩,⟨Z2241,(R Z7640 u92 92),Z2241,Z2241⟩,Z3465⟩,⟨⟨Z541,(R (R Z5594 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1580 93),Z6582,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2457 u16 16),Z3737⟩,⟨⟨Z750,(R Z6004 u108 108),Z750,Z750⟩,⟨Z1828,(R Z6971 u92 92),Z1828,Z1828⟩,(R u113 Z2612 113),Z4087⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4588,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 Z1178 87),Z6264,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z2084 45),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z372,(R (R Z5053 u56 56) u120 120),Z372,Z372⟩,⟨(R Z1411 u92 92),(R Z6450 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2314 109),(R Z7776 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩,⟨⟨Z564,(R (R Z5698 u56 56) u120 120),Z564,Z564⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6648 u108 108),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R Z907 u20 20),Z6054,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1851,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1851,Z1851⟩,(R u124 (R u84 Z2669 84) 124),Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4251,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z979 87),Z6122,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1945,(R (R Z7199 u16 16) u80 80),Z1945,Z1945⟩,Z2787⟩,⟨⟨Z194,(R (R Z4696 u56 56) u120 120),Z194,Z194⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2182,(R (R Z7453 u16 16) u80 80),Z2182,Z2182⟩,Z3333⟩,⟨⟨Z486,Z5252,Z486,Z486⟩,⟨(R u93 Z1495 93),(R (R Z6508 u92 92) u108 108),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2336 45),Z3635⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z5813 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1755,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1755,Z1755⟩,(R u49 Z2530 49),(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4454 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z6178,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1973,(R Z7355 u108 108),Z1973,Z1973⟩,(R u124 Z2976 124)⟩,⟨⟨Z270,(R (R (R Z4809 u56 56) u72 72) u120 120),Z270,Z270⟩,⟨Z1328,Z6366,Z1328,Z1328⟩,⟨Z2211,(R (R Z7481 u16 16) u80 80),Z2211,Z2211⟩,Z3427⟩,⟨⟨Z507,Z5442,Z507,Z507⟩,⟨(R u93 Z1528 93),Z6550,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2395 45),Z3707⟩,⟨⟨Z696,(R (R Z5972 u16 16) u80 80),Z696,Z696⟩,⟨Z1815,(R (R Z6933 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2577 49),(R (R (R Z4036 u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4540 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,Z6220,Z1133,Z1133⟩,⟨Z2030,(R (R Z7413 u16 16) u80 80),Z2030,Z2030⟩,(R u124 Z3033 124)⟩,⟨⟨(R u39 Z309 39),(R (R Z4933 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1380,Z6420,Z1380,Z1380⟩,⟨Z2247,(R Z7688 u92 92),Z2247,Z2247⟩,Z3491⟩,⟨⟨Z545,(R (R Z5621 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 (R u87 Z1590 87) 93),Z6590,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,(R (R Z2485 u80 80) u128 128),Z3758⟩,⟨⟨Z776,Z6014,Z776,Z776⟩,⟨Z1832,(R Z7017 u108 108),Z1832,Z1832⟩,(R u113 Z2616 113),(R (R Z4107 u56 56) u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z4606 u56 56) u120 120),Z148,Z148⟩,⟨(R u87 Z1190 87),Z6278,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2110 109),(R (R Z7432 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3211⟩,⟨⟨(R Z378 u16 16),(R (R Z5098 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1425,Z6458,Z1425,Z1425⟩,(R u109 Z2318 109),Z3578⟩,⟨⟨Z569,(R (R Z5721 u56 56) u120 120),Z569,Z569⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6680,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2514 113),Z3854⟩,⟨⟨(R u84 Z923 84),Z6066,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1860,(R (R Z7080 u16 16) u80 80),Z1860,Z1860⟩,(R u113 Z2713 113),(R (R Z4175 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24011 ok24011)
