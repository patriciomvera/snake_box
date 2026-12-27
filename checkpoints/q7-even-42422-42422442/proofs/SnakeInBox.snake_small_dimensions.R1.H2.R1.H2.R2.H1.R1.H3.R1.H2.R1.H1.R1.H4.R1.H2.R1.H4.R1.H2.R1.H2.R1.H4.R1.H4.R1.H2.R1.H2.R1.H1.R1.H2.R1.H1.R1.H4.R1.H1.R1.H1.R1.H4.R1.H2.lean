import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s25590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 7896026204447548293148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 9298122895628379537484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 114360215797796) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926016521) (lf 1008895937198424092) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234443) (lf 8264961087021922041886) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1130512368188047382) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946281) (lf 7674674288259443916838) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87420906365067) (lf 109964249923656) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 1134999473396514856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150857) (lf 1071984265065775208) (lf 14430150857) (lf 14430150857)) (lf 2072701)) (node (node (lf 10256777044239291965458) (lf 7527091316375616405520) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12416622761) (lf 100067638165556) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457348688) (lf 1153049057083326472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522847))) (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7896161312436369653788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 1008922872280514644) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 108863999754296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 11275624488) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856010252) (lf 8265096195010743402526) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750395921) (lf 15838961772) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 9002947957855609290808) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1225023080250851340) (lf 15033720928) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322573477) (lf 7822239236948668891180) (lf 134702322573477) (lf 134702322573477)) (node (lf 778267) (lf 140754334695542) (lf 778267) (lf 778267)) (lf 25636487262)) (node (node (lf 7896026205551422750854) (lf 8265096187314162008080) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 138550545711156) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 8264898036627138740254) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 1130512367248523272) (lf 13490512009) (lf 13490512009)) (node (lf 59930564993069) (lf 127556637229126) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 81000833945388945089052676) (lf 810743601377476654) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1360147563759878158) (lf 7822230227550390878248) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 7718215763) (lf 1130533259983028262) (lf 7718215763) (lf 7718215763)) (node (lf 139104664461493) (lf 1153051260133146692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 5829873768000938803216) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796951) (lf 954857686519414828) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 1269907) (lf 9297870667660967264284) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 116560447045686) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 127552879132686) (lf 7315726437) (lf 7315726437)) (lf 3473729))) (node (node (node (lf 4764852231) (lf 13087408144) (lf 4764852231) (lf 4764852231)) (node (lf 15637749927) (lf 95668115193886) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1130538755796418572) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 17181769832) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552966797) (lf 98966986162228) (lf 112711552966797) (lf 112711552966797)) (node (lf 11678351528) (lf 9298059825442386935848) (lf 11678351528) (lf 11678351528)) (node (lf 16443416725) (lf 1130531062973005892) (lf 16443416725) (lf 16443416725)) (node (lf 135805928128694) (lf 9003074071839315427408) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10537312389) (lf 92368640737296) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 7896125293534955274286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 9002839845076273135624) (lf 14832738461) (lf 14832738461)) (lf 3293455)) (node (node (lf 855771350710796430) (lf 6715398554930970476572) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 13422690376) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 17181081620) (lf 15906676901) (lf 15906676901)) (lf 3440973)))) (node (node (node (node (lf 286739) (lf 3195235) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 109961632350236) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 117661971955796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 135250937036836) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152082650513412) (lf 1135014318951071772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 7822320294045380313118) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 11007123492) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171752) (lf 7674737338654227218470) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 96217938911371) (lf 963882483530252364) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412501) (lf 9297942734051098345516) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761481) (lf 140753058463771) (lf 1761481) (lf 1761481)) (lf 141304224719085)) (node (node (lf 12282159251) (lf 7527172381168909221904) (lf 12282159251) (lf 12282159251)) (node (lf 417835) (lf 109963242962996) (lf 417835) (lf 417835)) (node (lf 17248821471) (lf 1153052355618258952) (lf 17248821471) (lf 17248821471)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 963856089681149980) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 9298167937122211463254) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 134152767569976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624270987) (lf 783720904101576748) (lf 13624270987) (lf 13624270987)) (node (lf 12684992677) (lf 1008893185466564638) (lf 12684992677) (lf 12684992677)) (node (lf 62127843385361) (lf 16375832692) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329415253) (lf 8781713129760258621496) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956873) (lf 16912769148) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025317) (lf 109962706092076) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 6124994647185017716744) (lf 1810643) (lf 1810643)) (lf 17249042656)) (node (node (lf 12416376969) (lf 1134986279256981520) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150015983770) (lf 963869283820683316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 135249326424076) (lf 1876131) (lf 1876131)) (lf 3195187))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 6641602572536254922782) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722466349) (lf 135253218738246) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 1008901980485435427) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745419407) (lf 7379517376979811090472) (lf 11745419407) (lf 11745419407)) (node (lf 16309182611) (lf 1130511270958104632) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513849524) (lf 8707800060372300988486) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 29139004465171) (lf 702640714223419408) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258023) (lf 9298122878036193493036) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 6789140484234552836104) (lf 8389369941) (lf 8389369941)) (lf 3178761)) (node (node (lf 10478164998020038606868) (lf 92369446043676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 138550679928886) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 17181032462) (lf 7852630117) (lf 7852630117)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 107212048302096) (lf 9597689991) (lf 9597689991)) (node (lf 15637749925) (lf 783713204097630238) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 1130531059349127182) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413527748780) (lf 17181802604) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046286980976582794) (lf 12215148598) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11544101008) (lf 9298077839840896450600) (lf 11544101008) (lf 11544101008)) (node (lf 65426780905495) (lf 1130517868967493702) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 1153055658985029712) (lf 7986913385) (lf 7986913385))) (node (node (lf 14295408773) (lf 8264916043329066860560) (lf 14295408773) (lf 14295408773)) (node (lf 3825655861) (lf 116559910174766) (lf 3825655861) (lf 3825655861)) (node (lf 794719) (lf 8560172030501967134728) (lf 794719) (lf 794719)) (lf 3195157)) (node (node (lf 8191210140077751713934) (lf 7895990175650529263644) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 1135017065582559304) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 127553416003606) (lf 1892455) (lf 1892455)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 7896125283639350624284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 123159664394326) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 114360350015526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11342520455) (lf 10940039198) (lf 11342520455) (lf 11342520455)) (node (lf 59926403964941) (lf 918821192918990878) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 13154607172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1990771) (lf 1153049059096592422) (lf 1990771) (lf 1990771))) (node (node (lf 783705509597364358) (lf 112163273179212) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864341) (lf 98967589650476) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843401) (lf 1130537662727225452) (lf 1843401) (lf 1843401)) (lf 9445872513900345131228)) (node (node (lf 14429708439) (lf 7822338300747308433424) (lf 14429708439) (lf 14429708439)) (node (lf 1548459) (lf 7896125296833490157620) (lf 1548459) (lf 1548459)) (node (lf 141302345474257) (lf 81373255860236) (lf 141302345474257) (lf 141302345474257)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 1134992876326748188) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455614661) (lf 1130481580922486792) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 114362363281476) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888523) (lf 918828892922937388) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218125) (lf 6715389554328785485864) (lf 15906218125) (lf 15906218125)) (node (lf 123709085556881) (lf 16846340214) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566517) (lf 8560181070686570725444) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 1008922877850550356) (lf 14026940557) (lf 14026940557)) (node (lf 134702322458773) (lf 8265060173910305767468) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 90169080578056) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 1220745) (lf 6715326497336932417564) (lf 1220745) (lf 1220745)) (node (lf 499741) (lf 1135006070466281524) (lf 499741) (lf 499741)) (node (lf 1892515) (lf 1153051256375050252) (lf 1892515) (lf 1892515)) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920724715757726105608) (lf 7822194193255813709854) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15638077641) (lf 10403020812) (lf 15638077641) (lf 15638077641)) (node (lf 110016824881924623630630988) (lf 130855843250256) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95117487743109) (lf 12080930868) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452239) (lf 819747498674798632) (lf 16040452239) (lf 16040452239)) (node (lf 12544200348022960848916) (lf 1130533261190987832) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023543) (lf 1153035867104346182) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 6715326490739862650896) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512781245968695318) (lf 7896017207143898185774) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8389369885) (lf 6789149491433807593480) (lf 8389369885) (lf 8389369885)) (lf 3293449)) (node (node (lf 846763051944411276) (lf 6420241642551826022428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 963870383332311094) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 8781587005880947834894) (lf 7852564517) (lf 7852564517)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 878300893853155356) (lf 10134610055) (lf 10134610055)) (node (lf 15637881001) (lf 7527082316872943042590) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114897932) (lf 1130512368053829652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584210991) (lf 135256305746036) (lf 7584210991) (lf 7584210991))) (node (node (lf 17043571204107) (lf 963877534855512118) (lf 17043571204107) (lf 17043571204107)) (node (lf 7717953587) (lf 11275206696) (lf 7717953587) (lf 7717953587)) (node (lf 14967038151) (lf 1130537660177088582) (lf 14967038151) (lf 14967038151)) (node (lf 206716105818216) (lf 9076870068527682142312) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 7822230220957683957892) (lf 95667175669776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466999) (lf 138550143057966) (lf 466999) (lf 466999)) (node (lf 778271) (lf 8560181037701221892104) (lf 778271) (lf 778271)) (lf 3277079)) (node (node (lf 352291) (lf 7822230220953321111580) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 13691125836) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986864231) (lf 7305658333195195957270) (lf 7986864231) (lf 7986864231)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 138553498501216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161865) (lf 134151559610406) (lf 7584161865) (lf 7584161865))) (node (node (lf 11342585993) (lf 783718697226534947) (lf 11342585993) (lf 11342585993)) (node (lf 11068316684945203691532) (lf 123155906297886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750395977) (lf 13959913552) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 7674737348549831868472) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 14362632278) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 810742498443296812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761931) (lf 140753461534830) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 118208171532435) (lf 117657408552976) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 116560312827956) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 101164465455116) (lf 827427) (lf 827427)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 6715371534432717832222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399367) (lf 16845438984) (lf 14027399367) (lf 14027399367)) (node (lf 15906726059) (lf 134153572876356) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 1008913530458210348) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 9297933724652820332584) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329734800) (lf 1130504672680280102) (lf 123159329734800) (lf 123159329734800)) (node (lf 112434676543674628493180980) (lf 9002947964452679057476) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422724115) (lf 1008923977362178134) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 108860778528776) (lf 2056395) (lf 2056395)) (lf 3260675)) (node (node (lf 237595) (lf 7822131141761518780444) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 7822338321638029361206) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 91268994875406) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 98966985793588) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 9297933719155262193694) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 1130512367516958732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 129757942218856) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552868493) (lf 963869282075574307) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468561) (lf 7822320299542938452008) (lf 11745468561) (lf 11745468561)) (node (lf 14832804037) (lf 140749836845083) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 1153052359779008582) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 8264852992934283558928) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 7527172397661583638574) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 1153012773199069192) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 8117414155484147122316) (lf 7822194192156302082076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 21475328056) (lf 7896125307828606435400) (lf 21475328056) (lf 21475328056)) (node (lf 15638241477) (lf 108861583835156) (lf 15638241477) (lf 15638241477)) (lf 3227975))) (node (node (node (lf 13355901063) (lf 954870333855924252) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 8264952079822667284510) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 10403102742) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 8560036937906308562980) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603750407) (lf 1135014320695902262) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 9298113868637915480104) (lf 16308936883) (lf 16308936883)) (node (lf 16577650839) (lf 1130537660848177232) (lf 16577650839) (lf 16577650839)) (node (lf 206715971502136) (lf 1153052362329145452) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47830836371463) (lf 7379508356586416799760) (lf 47830836371463) (lf 47830836371463)) (node (lf 466985) (lf 9298122879135705120814) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 8781587002582412951560) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 1400995) (lf 9297969746852769595420) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 954875278705459276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 8781587010278994346006) (lf 7986798631) (lf 7986798631)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 8264961085922410414108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 1008918474234003532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740061023700435124228) (lf 1008913529384468508) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15772000427) (lf 9297978755151535980574) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 1130531059885998102) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946257) (lf 8560118003799113007142) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387275) (lf 13691805772) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 6715398563727063498796) (lf 1482805) (lf 1482805)) (node (lf 1761493) (lf 1130534363923857512) (lf 1761493) (lf 1761493)) (lf 1711436585663037500)) (node (node (lf 10256777044238822162438) (lf 100065222246416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717040857256) (lf 7822239241346715402292) (lf 101717040857256) (lf 101717040857256)) (node (lf 193520556818512) (lf 9003074032256896827400) (lf 193520556818512) (lf 193520556818512)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 8265096193911231774748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 9298167936022699835476) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 114361557975096) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885787659) (lf 11274838056) (lf 2885787659) (lf 2885787659)) (node (lf 11611234469) (lf 9298113863140357341214) (lf 11611234469) (lf 11611234469)) (node (lf 62127843418129) (lf 16846258284) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 9076734934150581715000) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080250834952) (lf 15033172035) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322573461) (lf 7896026213243641315372) (lf 134702322573461) (lf 134702322573461)) (node (lf 680011) (lf 76974940848136) (lf 680011) (lf 680011)) (lf 17249042656)) (node (node (lf 10134659209) (lf 954842293356625936) (lf 10134659209) (lf 10134659209)) (node (lf 2056371) (lf 7896161325630509187124) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349)) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 756691606333358110) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 1130517864806744072) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 129755660517446) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 81000834017446539126980612) (lf 918829992434565166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8264952085320225423400) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 1130537658029604902) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 1153052359644790852) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 6346382602065745772560) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 9298113870836938735660) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 135249057988616) (lf 6510321741) (lf 6510321741)) (lf 3482023)) (node (node (lf 1269899) (lf 6346436651858344083484) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 117659958689846) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 130851414065166) (lf 7852597349) (lf 7852597349)) (lf 3506497))) (node (node (node (lf 2617434119) (lf 963877532305375248) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160359) (lf 7822203200455068467230) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 140754333827084) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 130857722298476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6346382602072256233604) (lf 1135006073083625524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95669055717520) (lf 112161460944936) (lf 95669055717520) (lf 95669055717520)) (node (lf 134704470204565) (lf 1130533261996294212) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 1153051260938453072) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147990677) (lf 6715389541134645952528) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 8265060175009817395246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1153022668803866632) (lf 16980353181) (lf 16980353181)) (lf 3457297)) (node (node (lf 999886538786652302) (lf 7527055294175667142684) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 138551887888456) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 91269531746326) (lf 16443547845) (lf 16443547845)) (lf 3539277)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 9298059818845317169180) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 123159530176596) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 17181212708) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205152083120300038) (lf 774708756708950046) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 16845668388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662171728) (lf 8707800042780114944038) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 96217938911367) (lf 1008918477656555596) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538930286629) (lf 6715425585324827770924) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101239497) (lf 140753058881640) (lf 15101239497) (lf 15101239497)) (lf 141304224719037)) (node (node (lf 14429642899) (lf 109960827043856) (lf 14429642899) (lf 14429642899)) (node (lf 1414163271698956314) (lf 900818889037381684) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 141302345490641) (lf 1153055654153191432) (lf 141302345490641) (lf 141302345490641)) (lf 3309861))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 127005875314855) (lf 9298122869240100470812) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 1135024762163953750) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 135252279214136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 810742494416699427) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 1134993975838375966) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192721) (lf 16846323828) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329415221) (lf 1153052358839484472) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14026940559) (lf 963886879429279828) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 112161729380396) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 7305586267904576503816) (lf 1810635) (lf 1810635)) (lf 2105568)) (node (node (lf 1237129) (lf 6346391615862070296604) (lf 1237129) (lf 1237129)) (node (lf 1548349) (lf 9298122882434240004148) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 17181016076) (lf 1925351) (lf 1925351)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 6715389548831227346974) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012101) (lf 1130537656016338952) (lf 15638012101) (lf 15638012101)) (node (lf 68726792429645) (lf 17181491270) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049483) (lf 95668451278894) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040452263) (lf 100066832859176) (lf 16040452263) (lf 16040452263)) (node (lf 8929188018558074372242) (lf 1130512370469748792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 8781587036667273412678) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509587) (lf 9297861653864642740240) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633258007) (lf 1008900882047959084) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820701) (lf 7305649318299359805448) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 10478164998020038606860) (lf 7895963154052764991516) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 7896161326730020814902) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 7674674275065304383502) (lf 7315693637) (lf 7315693637)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 734173611149213724) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 9297942726354516951070) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344237589254090412032012) (lf 1130533258372415502) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 134156391448686) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 954863187500105782) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1130531063107223622) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913337) (lf 1153056758496673872) (lf 7986913337) (lf 7986913337))) (node (node (lf 14295670933) (lf 9297933711458680799248) (lf 14295670933) (lf 14295670933)) (node (lf 31339772813353) (lf 117659421818926) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338079) (lf 9002893888271801679880) (lf 6510338079) (lf 6510338079)) (lf 3277077)) (node (node (lf 1335331) (lf 8264925057125391384604) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 116561923440716) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 134150485868566) (lf 7449944167) (lf 7449944167)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 8265060165114212745244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 14362214486) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 127554489745446) (lf 1908841) (lf 1908841))) (node (node (lf 13490004103) (lf 13087522846) (lf 13490004103) (lf 13490004103)) (node (lf 33538124849165) (lf 9298077834343338311710) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 16845930564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 1153051258119880742) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908614) (lf 14227767363) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987297813) (lf 7822230229749414133804) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159665344712) (lf 140754334613612) (lf 123159665344712) (lf 123159665344712)) (lf 9445872513900345131196)) (node (node (lf 12282159239) (lf 918813496337596432) (lf 12282159239) (lf 12282159239)) (node (lf 1548443) (lf 8265060178308352278580) (lf 1548443) (lf 1548443)) (node (lf 17248821457) (lf 7231790286609372577804) (lf 17248821457) (lf 17248821457)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 6346436652957855711262) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512069) (lf 1130484879457419272) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 127556503011396) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 11544059948) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 7527046293573482151976) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 2097179) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 9002902928456405270596) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940553) (lf 1135023665269669972) (lf 14026940553) (lf 14026940553)) (node (lf 6936804533563976614036) (lf 9298077842039919706156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 91268592222216) (lf 2056415) (lf 2056415)) (lf 3195139)) (node (node (lf 1515669) (lf 7379409283991684235292) (lf 1515669) (lf 1515669)) (node (lf 1024061) (lf 7527172402059630149686) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 82472901722126) (lf 1990891) (lf 1990891)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378424328) (lf 7895981169550786134046) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14027399305) (lf 16845471756) (lf 14027399305) (lf 14027399305)) (node (lf 110016382146554406048989228) (lf 134154378182736) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 13087703092) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 9297978760649094119464) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 1130534360702631992) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974963) (lf 1153049061244076102) (lf 974963) (lf 974963))) (node (node (lf 10182836931262867980292) (lf 7379409277394614468624) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 8264952088618760306734) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 7305658325498614562824) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 990878240020267148) (lf 6641602571436743295004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015575691422) (lf 9298122883533751631926) (lf 105015575691422) (lf 105015575691422)) (node (lf 6778560549) (lf 1153051256509267982) (lf 6778560549) (lf 6778560549)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (node (lf 15637749897) (lf 98966650126366) (lf 15637749897) (lf 15637749897)) (node (lf 114912724082885) (lf 1130531059751780372) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995246) (lf 17181868148) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 17043571204103) (lf 1008906378532012067) (lf 17043571204103) (lf 17043571204103)) (node (lf 92487031301390908245950482) (lf 138549740404776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577716439) (lf 1130538759688732742) (lf 16577716439) (lf 16577716439)) (node (lf 1693418338862825528) (lf 1153052362060709992) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1237015) (lf 8264925050528321617936) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 8265096203806836424750) (lf 3825655849) (lf 3825655849)) (node (lf 15101321375) (lf 9002902895471056437256) (lf 15101321375) (lf 15101321375)) (lf 3391773)) (node (node (lf 417827) (lf 7896017197248293535772) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 138552156323916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 7674674279463350894614) (lf 7449927751) (lf 7449927751)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 16912449648) (lf 1646665) (lf 1646665)) (node (lf 7584161833) (lf 135251071254566) (lf 7584161833) (lf 7584161833))) (node (node (lf 13490069641) (lf 783718705078321192) (lf 13490069641) (lf 13490069641)) (node (lf 11068532865973856059428) (lf 10604118046) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62127843418185) (lf 16846028880) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662547) (lf 9002902921859335503928) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 14362001475) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740197) (lf 9297969755648862617644) (lf 101716973740197) (lf 101716973740197)) (node (lf 761883) (lf 140754334629998) (lf 761883) (lf 761883)) (lf 210014640652382)) (node (node (lf 100615985488007) (lf 123154966773776) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 117659824472116) (lf 1564827) (lf 1564827)) (node (lf 843843) (lf 107761535320076) (lf 843843) (lf 843843)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 7379454321087469649950) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 1130494775062216712) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 135253084520516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888517) (lf 94568939651116) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049810471) (lf 7379481348182792060968) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159329702032) (lf 1130511269750145062) (lf 123159329702032) (lf 123159329702032)) (node (lf 139104664576213) (lf 9076734940747651481668) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422740499) (lf 117658683834454) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 138550008840236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 253979) (lf 7895918118056491204636) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 7896125297933001785398) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 101164599672846) (lf 1990819) (lf 1990819)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 900827137522073616) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 6715398556030482104350) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 1130531059214909452) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 130857453863016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 963869287243235380) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745435793) (lf 7896107275837910876200) (lf 11745435793) (lf 11745435793)) (node (lf 16443482325) (lf 140754334187576) (lf 16443482325) (lf 16443482325)) (node (lf 7986667575) (lf 1153055658313941062) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 711647913478176784) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 109962840309806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 7305739390291907379208) (lf 16980353237) (lf 16980353237)) (lf 3293453)) (node (node (lf 1302559) (lf 7895981168451274506268) (lf 1302559) (lf 1302559)) (node (lf 2621500) (lf 116561655005256) (lf 2621500) (lf 2621500)) (node (lf 15638241445) (lf 127553281785876) (lf 15638241445) (lf 15638241445)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 963856087935901724) (lf 13356032135) (lf 13356032135)) (node (lf 3020251147) (lf 810734801861902366) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871693) (lf 16845553686) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040935598) (lf 8560118002699601379364) (lf 16040935598) (lf 16040935598))) (node (node (lf 81604190059559036492267526) (lf 13423370312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 8265105207707556298792) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1130538760359821392) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 1153056760509939822) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 7527082309176361648144) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 1008901981559586862) (lf 101717107974313) (lf 101717107974313)) (node (lf 1585320401457348688) (lf 9002947931467330224136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927)) (node (node (lf 1466531) (lf 7527091322972686172188) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 9298113888429124780108) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 1153051257046138902) (lf 6912794663) (lf 6912794663)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 9297978754052024352796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 9298167931624653324364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 130852890460196) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205138888510980100) (lf 89620667564060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452171) (lf 7527172388865490616350) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 1130537656955863062) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 1153022670817132582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365063) (lf 954875282128011340) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 95669054717996) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101255881) (lf 1130537662458789992) (lf 15101255881) (lf 15101255881)) (lf 1711436585662906428)) (node (node (lf 10256777044239291965446) (lf 7822239221555506102288) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499763) (lf 7896026217641687826484) (lf 499763) (lf 499763)) (node (lf 193520556802128) (lf 1153051256106614792) (lf 193520556802128) (lf 193520556802128)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9298113862040845713436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1135023662652325972) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 127555697705016) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 963862690173468712) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 963857189192777758) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 15972810779) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566579) (lf 1153035866164822072) (lf 8389566579) (lf 8389566579))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447589) (lf 8264961094718503436332) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765570287955020955674) (lf 78074452492296) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 2105596)) (node (node (lf 12416376981) (lf 9298113855443775946768) (lf 12416376981) (lf 12416376981)) (node (lf 2056363) (lf 954862084565925940) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 130851279847436) (lf 1990885) (lf 1990885)) (lf 3408175))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999399) (lf 9297915704756752678942) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027399365) (lf 1130531058946473992) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930637) (lf 130855172161606) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 11678277678) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452267) (lf 810740299420041256) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 1153055658179723332) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 85771570872336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 8265105209906579554348) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 17180983304) (lf 8389402717) (lf 8389402717)) (lf 3514795)) (node (node (lf 1286173) (lf 6641584557038233780252) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 123157516910646) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 134149948997646) (lf 7047258181) (lf 7047258181)) (lf 3522881))) (node (node (node (lf 4764917767) (lf 1008895936393117712) (lf 4764917767) (lf 4764917767)) (node (lf 12416524453) (lf 7895990176750040891422) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 10403037198) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930401964) (lf 134156257230956) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7526974222789667537028) (lf 1135014320561684532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11678351504) (lf 8265060171711282511912) (lf 11678351504) (lf 11678351504)) (node (lf 9003002017000365523092) (lf 1130537660042870852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805122822326) (lf 9076870055333542608976) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14295474325) (lf 7379472327789397770256) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 918829989012013102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (lf 3522833)) (node (node (lf 999903581552459926) (lf 95667980976156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 954873079682203720) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 108861718052886) (lf 16443547813) (lf 16443547813)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 112160655638556) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 14227996756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205152083120300036) (lf 810737553727979550) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 24741897609229) (lf 7822338308443889827870) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 16845684774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662138960) (lf 9002947947960004640806) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6420178585566483398790) (lf 1008918479804039244) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 7379508371979579588652) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843413) (lf 140754334580840) (lf 1843413) (lf 1843413)) (lf 141304224653501)) (node (node (lf 10671546503) (lf 900799097828081680) (lf 10671546503) (lf 10671546503)) (node (lf 1564861) (lf 112162266251316) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 1153056753664835592) (lf 15101305041) (lf 15101305041)) (lf 3326245))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 1008892085954936860) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259970569) (lf 1135030259722092640) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541313192) (lf 17181376568) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1155085) (lf 810742501865848876) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 6420241649148895789096) (lf 15906218149) (lf 15906218149)) (node (lf 12396716473473078755400) (lf 16509747227) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 64329148440629) (lf 1153055657374416952) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9731940489) (lf 963886874261880899) (lf 9731940489) (lf 9731940489)) (node (lf 103915996881045) (lf 7822338316140471222316) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 7674521149379438624776) (lf 2056413) (lf 2056413)) (lf 17249042656)) (node (node (lf 1515671) (lf 6420178592157042720796) (lf 1515671) (lf 1515671)) (node (lf 499765) (lf 1008905280094470196) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 8781478918390379118604) (lf 1990887) (lf 1990887)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 7527046288075924013086) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495625) (lf 1130538755527983112) (lf 13490495625) (lf 13490495625)) (node (lf 59930162339885) (lf 127557308317776) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112710479093899) (lf 819754099167117364) (lf 112710479093899) (lf 112710479093899)) (node (lf 12819226767) (lf 7896026211044618059816) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 1130517868027969592) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 9002947965552190685254) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29139004465157) (lf 6420178585559972954128) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 9298167914032467279916) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 8560027915313891016712) (lf 8389369933) (lf 8389369933)) (lf 3227913)) (node (node (lf 103914386137229) (lf 8264898035527627112476) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 8265096208204882935862) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1153022669206519822) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 774708756574732316) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 6715425577628246376478) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827885064449117683724) (lf 1130494775867523092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211051) (lf 135255903092846) (lf 7584211051) (lf 7584211051))) (node (node (lf 7527046286980976582788) (lf 954870335600754742) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 117659019165736) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 1130533262130511942) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986815033) (lf 9003074085033454960744) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516339626117) (lf 7379481334988652527632) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 123156980039726) (lf 3825655861) (lf 3825655861)) (node (lf 778327) (lf 1153029265873731592) (lf 778327) (lf 778327)) (lf 3162391)) (node (node (lf 303139) (lf 9297942725255005323292) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 117661435084876) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 135249997512726) (lf 7047274567) (lf 7047274567)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 9298077833243826683932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 138552827412566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274537) (lf 129753513033766) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731907717) (lf 954852741804097566) (lf 9731907717) (lf 9731907717)) (node (lf 59927477723173) (lf 116558836432926) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898083468) (lf 13288824902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679219) (lf 1153052357631524902) (lf 7852679219) (lf 7852679219))) (node (node (lf 783713206178758790) (lf 14228676692) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 7896017206044386557996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778333) (lf 1130537662861443182) (lf 778333) (lf 778333)) (lf 9445872513900345000124)) (node (node (lf 14429642887) (lf 9298077826646756917264) (lf 14429642887) (lf 14429642887)) (node (lf 2056381) (lf 918833287546896436) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 90169349013516) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 6420223629252828135454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147973) (lf 1130485978969063432) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 129755526299716) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957921293) (lf 1008900880973791267) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 8264916056523206393896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229187940496) (lf 2097307) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329300533) (lf 1153030369411907652) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 936828446616682632) (lf 1135023662652096579) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 116559775957036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 101164197019656) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 1515657) (lf 7526983236581629083676) (lf 1515657) (lf 1515657)) (node (lf 4094074925) (lf 109963377180726) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 7674521152677973508110) (lf 1925315) (lf 1925315)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 11342766245) (lf 8264916051025648255006) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035209) (lf 1130494775330652172) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 135253889826896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95118293082253) (lf 954862087988478004) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 7527172394363048755240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916741) (lf 1130537659237564472) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 1153051260267364422) (lf 974935) (lf 974935))) (node (node (lf 10182981059645083369476) (lf 7526983229984559317008) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 100067235512366) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980386013) (lf 7674593206973476683784) (lf 16980386013) (lf 16980386013)) (lf 3178765)) (node (node (lf 990895282651873428) (lf 6715389547731715719196) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 21475328056) (lf 1008906379606097974) (lf 21475328056) (lf 21475328056)) (node (lf 15906709733) (lf 101165002326036) (lf 15906709733) (lf 15906709733)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 7822230222052832739358) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 1130533258775068692) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935654) (lf 17181884534) (lf 16040935654) (lf 16040935654))) (node (node (lf 25840603766799) (lf 1008906378532118582) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 7896161319033439420456) (lf 12282405043) (lf 12282405043)) (node (lf 16577650887) (lf 140754334302278) (lf 16577650887) (lf 16577650887)) (node (lf 206716105818168) (lf 1153055660595642472) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 30238650327059) (lf 783705507516235792) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639465) (lf 8265105211006091182126) (lf 3825639465) (lf 3825639465)) (node (lf 14967038111) (lf 1153030365385375752) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 1351843) (lf 8264952078723155656732) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 7896161338824648720460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 7674728322658879438870) (lf 7449927719) (lf 7449927719)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 10469900316) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 963886876006727764) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 17181229094) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13490266249) (lf 900812295390167080) (lf 13490266249) (lf 13490266249)) (node (lf 11068532857727317475340) (lf 138549069316126) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388905489) (lf 15570526312) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 8707800052675719594040) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898505) (lf 14362894422) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 7527091331768779194412) (lf 134702591025331) (lf 134702591025331)) (node (lf 778323) (lf 1130538762775740532) (lf 778323) (lf 778323)) (lf 25636552814)) (node (node (lf 118209782210711) (lf 9664593936) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 123157382692916) (lf 2056383) (lf 2056383)) (node (lf 876611) (lf 108861046964236) (lf 876611) (lf 876611)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 7527028273677414498334) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 1130504670667014152) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 17181474884) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932933) (lf 1135001672419213347) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 8264925063722461151272) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229187940496) (lf 1130512369261789222) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576181) (lf 1153035866970128452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 1135024764781297750) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 7896161321232462676012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 127552476479496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326211)) (node (node (lf 1286299) (lf 8264852999531353325596) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 8265060179407863906358) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 108861181181966) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193))) (node (node (node (lf 1543626759) (lf 10939924496) (lf 1543626759) (lf 1543626759)) (node (lf 12416524455) (lf 7379481342685233922078) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1130533258238197772) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 134155988795496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 1008905283517022260) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611218065) (lf 8265042157312772997160) (lf 11611218065) (lf 11611218065)) (node (lf 16443416773) (lf 1130512371275055172) (lf 16443416773) (lf 16443416773)) (node (lf 135805928259798) (lf 1153056757825585222) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339626131) (lf 9297870661063897497616) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 112161863598126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 7674674271766769500168) (lf 14832803997) (lf 14832803997)) (lf 3162383)) (node (node (lf 1288081172555055126) (lf 8264916049926136627228) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 2621496) (lf 117661166649416) (lf 2621496) (lf 2621496)) (node (lf 16443613413) (lf 134150351650836) (lf 16443613413) (lf 16443613413)) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 963859940924637212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 9297969747952281223198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 1130504671606538262) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902830) (lf 1153022670682914852) (lf 16040902830) (lf 16040902830))) (node (node (lf 9961448974183116652550) (lf 963880284506996808) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 1008898683024703528) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 140754334384208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 1153056760912593012) (lf 2056435) (lf 2056435))) (node (node (lf 10256632915856606773254) (lf 98965710602256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 9298167915131978907694) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348688) (lf 9076734907762302648328) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473695)) (node (node (lf 1351717) (lf 100066027552796) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 8265105227498765598796) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 91270471270436) (lf 16040927463) (lf 16040927463)) (lf 3440993))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 7527172387765978988572) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1135019264605814860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 134151425392676) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 1134996726765027356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 109961766567966) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 1130538756467507222) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 7674728331454972461094) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938927759) (lf 954875284275494988) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412517) (lf 8264925065921484406828) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843415) (lf 1130538761970434152) (lf 1843415) (lf 1843415)) (lf 1711436585126035516)) (node (node (lf 10671546515) (lf 8264961079325340647440) (lf 10671546515) (lf 10671546515)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 15101321425) (lf 9076870015751124008968) (lf 15101321425) (lf 15101321425)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 8265105201110486532124) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 1008923971792142422) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 129754720993336) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624254603) (lf 92369916395560) (lf 13624254603) (lf 13624254603)) (node (lf 15906218155) (lf 9298122870339612098590) (lf 15906218155) (lf 15906218155)) (node (lf 53331750363153) (lf 16846274670) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679253) (lf 1153049060304551992) (lf 7852679253) (lf 7852679253))) (node (node (lf 9731956877) (lf 1335408) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 9297978762848117375020) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 1152999579059339272) (lf 1827037) (lf 1827037)) (lf 17249042656)) (node (node (lf 1237141) (lf 9298167898639304491024) (lf 1237141) (lf 1237141)) (node (lf 2056347) (lf 8265105214304626065460) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 134149814779916) (lf 1876163) (lf 1876163)) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 6420241643651337650206) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930605) (lf 134153707094086) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743115) (lf 963865988708352046) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819226791) (lf 9297969753449839362088) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 140754334040102) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 1153056757691367492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 7822122127965194256400) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 963864885774172204) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321693) (lf 6125057697579801018376) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 7379454319987958022172) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 12214730806) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 135249460641806) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 1008913528579162128) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 8264925058224903012382) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162573) (lf 1130512367651176462) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 135255768875116) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046280383705464964) (lf 918834390481076278) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11678318736) (lf 918826690477129768) (lf 11678318736) (lf 11678318736)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 1153052360450097232) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925125) (lf 94567664025616) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 9298077843139431333934) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 7674728314962298044424) (lf 6510338135) (lf 6510338135)) (lf 3178773)) (node (node (lf 999903581552459918) (lf 7822203199355556839452) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 1008916275210747976) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 114359276273686) (lf 15369543845) (lf 15369543845)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 7822338307344378200092) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 138552693194836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907719) (lf 918823944785068062) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964965) (lf 7896125284738862252062) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 16845832248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792527921232) (lf 9076734924254977064998) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 711647915559436422) (lf 112161125695564) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864357) (lf 7527082324569524437036) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745097) (lf 1130534364192292972) (lf 1745097) (lf 1745097)) (lf 139104664527037)) (node (node (lf 12282224791) (lf 112159850332176) (lf 12282224791) (lf 12282224791)) (node (lf 1548467) (lf 7822338320538517733428) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 78074720927756) (lf 17248821469) (lf 17248821469)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 9298167905236374257692) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108407095464) (lf 108864805060676) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 15944059559947) (lf 819749693805658147) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992653) (lf 6641602578033813061672) (lf 12684992653) (lf 12684992653)) (node (lf 12396716465226405969936) (lf 16510050422) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566549) (lf 1153056756886061112) (lf 8389566549) (lf 8389566549))) (node (node (lf 114908697043081) (lf 963886881576763476) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859460773) (lf 7896125292435443646508) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827027) (lf 1153003977105915912) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 12416360585) (lf 6641539521041959993372) (lf 12416360585) (lf 12416360585)) (node (lf 499757) (lf 9298167918430513791028) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 8781587004781436207116) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 94568603549726) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 1130484879725854732) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 129756331606096) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321394720901) (lf 918833290969448500) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040583343) (lf 8264961092519480180776) (lf 16040583343) (lf 16040583343)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 9076734941847163109446) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46731190509573) (lf 6641539514444890226704) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512781245968695334) (lf 98967723868206) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6241755165) (lf 1153011673687425032) (lf 6241755165) (lf 6241755165)) (lf 3260681)) (node (node (lf 121506572181645) (lf 756690506821730332) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 8265105215404137693238) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 8707800029585975410702) (lf 7852564549) (lf 7852564549)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 783715955829489692) (lf 13355786375) (lf 13355786375)) (node (lf 12416524425) (lf 7379508364282998194206) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947084) (lf 1130504671472320532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 17181818990) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 963870386754863158) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 123156577386536) (lf 3557187603) (lf 3557187603)) (node (lf 14430134471) (lf 1130534361642156102) (lf 14430134471) (lf 14430134471)) (node (lf 7852597305) (lf 1153051262549065832) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136348821) (lf 7527055287578597376016) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655849) (lf 11677859886) (lf 3825655849) (lf 3825655849)) (node (lf 6376054815) (lf 7674737322161552801800) (lf 6376054815) (lf 6376054815)) (lf 3211543)) (node (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 17181098006) (lf 7047274535) (lf 7047274535)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 116558702215196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 15033303136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161893) (lf 130853024677926) (lf 7584161893) (lf 7584161893))) (node (node (lf 11342520453) (lf 774711505823563816) (lf 11342520453) (lf 11342520453)) (node (lf 59926403915789) (lf 117658348077086) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 16845946950) (lf 1712209) (lf 1712209)) (node (lf 13651122103080490516530) (lf 7674728341350577111096) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1187857) (lf 14362001443) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 8264952087519248678956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761939) (lf 1130538762373087342) (lf 761939) (lf 761939)) (lf 9445872513899808129212)) (node (node (lf 14429905047) (lf 116557896908816) (lf 14429905047) (lf 14429905047)) (node (lf 1564851) (lf 9298077846437966217268) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 91268860657676) (lf 843877) (lf 843877)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 6641584558137745408030) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 10402988040) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 130855037943876) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 1008900885470511148) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 774711502401011752) (lf 1433647) (lf 1433647)) (node (lf 114912656949392) (lf 2097403) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727329169461) (lf 8707800059272789360708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1543675923) (lf 1135023667417153620) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 117659287601196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 107761266884616) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 101165137297544) (lf 86871887822876) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094074909) (lf 112162400469046) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283)) (lf 3522875))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335525) (lf 774706004842872862) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012041) (lf 1130504670935449612) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639725) (lf 17181573200) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112710479126669) (lf 954870335466537012) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745468585) (lf 109962437656616) (lf 11745468585) (lf 11745468585)) (node (lf 16443416787) (lf 1130538758749208632) (lf 16443416787) (lf 16443416787)) (node (lf 974903) (lf 9076870049835984470086) (lf 974903) (lf 974903))) (node (node (lf 10537312403) (lf 86871082516496) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 8264961095818015064110) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 8560036922513145774088) (lf 15101304989) (lf 15101304989)) (lf 3195149)) (node (node (lf 990895282651873420) (lf 94568469331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 21475328056) (lf 112163608428616) (lf 21475328056) (lf 21475328056)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 7896017198347805163550) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1130538756333289492) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 6789149506826970382372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 25840603750411) (lf 1135007172595253302) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 8265096200508301541416) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 1130531063778312272) (lf 14430036119) (lf 14430036119)) (node (lf 206716105719864) (lf 1153056760107286632) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 47830836371475) (lf 9297942718657935556624) (lf 47830836371475) (lf 47830836371475)) (node (lf 466997) (lf 963865985285799982) (lf 466997) (lf 466997)) (node (lf 123160269340830) (lf 8707800026287440527368) (lf 123160269340830) (lf 123160269340830)) (lf 3522845)) (node (node (lf 1368227) (lf 810733702350274588) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 8265096220299510841420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 7674737329858134196246) (lf 7986798663) (lf 7986798663)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 138548935098396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 9298122900026426048596) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 107764488110136) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454313395251101828) (lf 900812289283219496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532865973856059404) (lf 7896161313535881281566) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192781) (lf 16846225512) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 8781587028970692018232) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 15033172003) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 100067101294636) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 140754334679156) (lf 778315) (lf 778315)) (lf 25636552798)) (node (node (lf 118209782145159) (lf 138548129792016) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 12080513076) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 114358605185036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012103) (lf 1130511267736879112) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478797) (lf 114362497499206) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217805837) (lf 1135001675037114412) (lf 42334217805837) (lf 42334217805837)) (node (lf 1360147563759878182) (lf 9297942731852075089960) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 1153049061109858372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 1135024762163740739) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 1302683) (lf 711654510547943452) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 9298077847537477845046) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 2617368583) (lf 9664225296) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 7527055295275178770462) (lf 11342766217) (lf 11342766217)) (node (lf 1053954476615417994) (lf 1130537656284774412) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 135255500439656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112711552835717) (lf 1008913530995081268) (lf 112711552835717) (lf 112711552835717)) (node (lf 95669055717520) (lf 900812291967615016) (lf 95669055717520) (lf 95669055717520)) (node (lf 14295802005) (lf 1130517868833275972) (lf 14295802005) (lf 14295802005)) (node (lf 135805928259766) (lf 1153049061915164752) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283283) (lf 7379454313390888255504) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 7822338317239982850094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 8560117987306438590472) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 1288081172555055118) (lf 9297933718055750565916) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 565315) (lf 123158724870216) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 135249863294996) (lf 15906676933) (lf 15906676933)) (lf 3391821))) (node (node (node (lf 1122313) (lf 963877533110681628) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 100066161770526) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1130511268676403222) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 1153049058962374692) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9961448981879698046982) (lf 109958679560227) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 9298167911833444024360) (lf 16308920467) (lf 16308920467)) (node (lf 15101255893) (lf 1130533264412213352) (lf 15101255893) (lf 15101255893)) (lf 2056427)) (node (node (lf 10256777031044682629126) (lf 8264952072126085890064) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639145) (lf 1135002771931398190) (lf 12416639145) (lf 12416639145)) (node (lf 193520556818524) (lf 1153035862943596552) (lf 193520556818524) (lf 193520556818524)) (lf 3490079)) (node (node (lf 29140078370853) (lf 7822239228152575868956) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 963882477960216652) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 101166076067876) (lf 16577798375) (lf 16577798375)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p25590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x404432f47cb9fa61f2a816c6990db940960269024a0570984313502983de17ec11142398c0608e2811c3e12046103a813c4f90dc140962258406a047139c37042af801a00742f184dd080d0a9615782a5075140867be87d6a02f405c3cc501f8fee1e5a80ec5310915406e158848901cd40663a990178f721f747ef50159f7a2042809c661202316cc362478180f61e02807c5e309ba3f1a794c3e71e51000e02b818300060222802c34d200917de2fb84e9081d403604487518fee1d421b1c60b00de105a1b0c361072e0d8a805c03f024a3faa804c5d70c553cb60f68f2ca00b07bc80247938f261d7e417875ea00f13dc20b50058bde018c111441187d21042801c1ef026e0d0c11181830f2a40064118770867b01d420a4339867a0e3c19c4f7b80f63dea7ffc4f508213ff61d983ad075e2c6a7fdcffb1ffa380c1248e249ffb09341278dfe9ff734f469a824b1a611b3e0fa804704211b262b585188cd31b3c2d286c88ccb19a42d186649ff3153405c8fad0c9e0a7c42287a190521e827fbc5e704313fd631a867687271a6436341e787260e342b981e69fe70f341ad4ff18b42168c33b47d580ce0f84310840d902220e43ea840c9fdf12ac2518bee902f1ee440b420383da00d414b82029fdb02940884feb814a039a372c6fb0e4d1b8637085ad0dc920d60888281014a0ad23dbc38b0f8e1eda3d8c8350f61075e0de81d69fd307e414080289f9b016c7e64fe78bfa19d21a2c34504453f9615b86789fc717ec7ef4fe18596182433c4fdf87c21032167c2cf0ced3f7630386749fb70f84033840e9fb30b4433d482d904620b27ebc2f507513f563c787488f0b1e147e9c83b0e953f463c788109f9f3ef43f24fcd87c210340438fcb8faa20e43a44fc99a821ba46a147ed906a1fb27e3c3e7089a010c2034fc58b7a1bf434f853c9f8717f43134fc18a161cb2419c8430dea1d063a088329f7f0ecc38143f587be0fd26c9c035007a364a7dec8390fa93eee0f682029f631bf47d84fb98e121c927dbc3df0b8a10a41fa4fb58eb21e1a7d9c2a707513ec634d853c9e5b0c342e38039040903b6361871481d303a400780ec8d7f0f3c79645198a3215fa35dc6bf0d7616f27d7c6d50e353eb61de864f0e0d3eae2c0851987b611c640088030f8507960df81e488db11b428c84708fe315042bd44ed89da1fc43bd47178abe1c5a7cec04d08051cd600f80190aea043a399c00b0e6a1cca23ac0a708ea039a6f1c58118f31c841accf0d0ff108e60fb835704c608da089c05700b2016c02a8053022636f46f28e0f059207dc7d38e410472183472486ed1c4209741ab823084733e9c72081f71f5608e471083590dda392220cc5c70405044e08b805700b2015402983e91f3a31e46d98de30592183c08984191f0615d41e781e49f3b047c02c805500a63e746df8e110592183c7d38f831f5639341ac8e230dda39527d5c1f704ba0d5c11b4fa989ea105a7d3c1f70c06098411a4fa585fa0ea27d1c2f506b93e861d983da9f3f0a2c1724f9d80a6104e1f484129f370f9c0fa804f00513e6623f84b68ed320ec3b44f978bce013c20247d18fee1f427cac83b0f09104e27b843908253e4e21d8f918c023e323c6c4f50dc51cfe39f878c858f00a4055c1c301550b0e16382c307513e3e1f484129f1b0fa420a478187d23e323a3c7810b021d1c4024f89803e06823bccf890ef13e3630784149e07155c7814f8b878e07527c4c84d0ff105a60ad8169005107562ae81d49f0f0fa420c4f859eea16027c1c1f70c1e08e23acc82f0eb13e060aa87cf0ed7208c3b5481d905e20727bfc6fb0e2d3df641d87ca9ef7183c11b4f79903a20bc3e64f778ee61fea3cfc8410f3d3dd641f87fa8fe7200c3f947f18e821fc27b6c1bd1ed93dce3e887f70f153c162b08f049edb158c7b64f718f9620ec4094f6f837e070c0874f6d8796075a7b5c6b107721c127b4c8250d153d9e2ff86248c5f175c36385ad0c4918b631685a10c5d3d962d085a30ce91d163a288469097181436f48259096213441248278bfa18b23a1c743104d3d0e1dd8f429ec73c3441e4f61907e3d461db8f509ebf0d941cf82d49ebb07e40fd83a89eb70f6478387209eb3117429e4f5784760ba27aac6fb0792197438c4f53848238227a8c5510d621c127a7c7430ec604827a6c7bd0ee721043b94f4b9e720f5a3d6c8410f593d261f583ed0a793d1e25f84d281bf037c10682b49e8b0ecc3238f3a9e87154432387069e830bd479fc27f07820ea279ec1b90aa2072279dc3770d620f5c3818f39907e1ef279bc3c31e6b058c7804f33840e0b9a798c2ed06a13cbe2a887049e5b06fc0c781e49e57175c3124f298bc6101a793c7830f1f20e43c7467d9e0e0f7233dc67b0b5619f2792c85707ae1f163a387c4900f19c436b871c8e631cc4403859e9e470f441724f218582214c3d3c8290f4d3c7e3388f1d8ae21c823d1c84d0f453c6e09e80289e3306fc0f34f17841609d241fc841107d3c560dd83db03be3c4e3dd8f11909a1de2787c8550eff200c3bf4f0d909a212a785c59f102220e44034f0987b63c1e425884d0f753c160de80e11e070f1c0eb4775876206e41ed80b50f86072c3a2c7450ee907560de816503a93c060de81d49dff06e42a383b1039116160dd856b03b9160e2c285150b05) (q (ReplayFast.packedGroup 6 0xd5411850ed85520c9410850eb8c1e08d2874c5f300b600ac08f90e51fbd439e02a8fb321cb3f2c04250e38e5e1d540614f7187ea3dc4310412580d20494052883aa1c300ec1868204a1bf018c1a18222a1bb164c25d50db8bca085a86cc2f5079a0d7a86bc5a11f19435606c848ea1a7062c0a250d184da010403690caa19f176c10a50cd8fa61cfc10250cb8c06176c864d03f046a085c7a08214a18f179c10b44498086112404f50c58bce0852861c2ab042943067ca836d040942fe3b58788a17b010c227809ea0ff058c1e185611e01402e01e85c70c42204c7be8f9507ea3eec230828b2015411e24084bca0770b4481d44958bde091c110448f891e14ac24a483b8bf6019c3c7904704410b4e169883aa0af41fc815417d826e05f23f2c03708ca1f923f3c57f0a4a1fea3f2c4af0fce1f947be8fbd20ad42ee17a8332a173183411a50b7850e16f285ad0211f6542ce2718408a15717f485550b18f9242be7de8fe2a15b118c7db508da11a12ba855c5d50c4d42a61c881d6a09b018c82650159fbe1a1480a50a78aa6122a0afc15f028940ae01b902aa14b1a6483850a38b9e0fda850c4df080d427e1c683648e6f1cdc07e509d8a62165284dc2730c594266036825f013d425e17b8144a12b2dac0bd8b54a12717fc816509186ee25f23afc56103a51cde3af8736a11f097c0368840a11b1ea43e642c783c614bc163508b8ae6078a844c4e31e51421e0378f8e858f07840f18397073214c40a282c6a10b11740554f5f879a3d7a841c46507e9415e82b83f4a0ff3dc4820507b9e22077282ac5ed1fbd41062e28620a05711947db484d909a3f8a80fc38d06b93fe606280289f5f15cc78c4f318aae074a426c7dd0f320882420c2cb1077182411a48398ed6002a417c60f082d20ae3008416905303dc399470f8bba1c3a407c5470afd050e7a48142901b1774820423784ba08da405c3bd1ff1200e1f3907e900301cc83d47f78baa40aa3fac067203d17de1f085f68fd3019c82a441983da1062076c6fb01d91f7e2b68fae839306e40e441df8376077a100c1ed040108160f68204839706e40e541c78372071a1f8c3df07e10fce1ef83f287f30f7c1fc47c786d23cc20eec1bb03b908960f78224843f07bc10f440f87c2103a110c1ef04411dde3e387768ecb1f1c3b247b99006200239ec7b90e791d4e3dc87528e771fdc39d47db8fee1f6a3b0c7f70ec11d6e3fb875a8f3720a43cd476390521d8a292c8410a490e2e420838a8f6b21043ef47af909a1eba3d4c82f0fd10bce41d82f28eaf20ec3ab472f90721cba34bc82b0d2d167e407859e8f3b20342cf47399016167a292c7f50a490e2e3da838a85e71ea4179427d8f3a09f2005c73900151cde39b800a8e5f1cbc005473b8e76002a39ec73d0015404e38485dd2025413e0de904ea103181c2084fb380c23eca814c06720510cf61f4833c9fef07d47fb42038b9a080a7f1c0671fc5364e01c8d928e2f1bec38b4f2d84963cb27cec3e71f39104e03c84129e0706f4781414583820512350c6fd0d410a260fc8288846b07dc11a423383ee08ca22fc3eb08bd07460de81d083a706f40e941d9837a076210cc1f50431085e0fa8216842707d4109421583ea0852118c1f70461100e1f3840288130f9c204463b8dfe18ea38ac6fb0e291c4e37d87128e231bec388441787d2105a180c1fb0601132e1f684ca842307d410841e3837e078a0f4c1bf03d107860df81e08e331bec38c4f2f877e3cba202c3e7080910061f3840089f7182c27d423980ee08e27d3c0731f4d3e0e03d8f829f2f0f9c7cb4f558abe3d5283fc481080941f60c38028a0f7097c094809ea0f311047c6507780de41d63038f8c86c711041f484f506c5405e80b9028a08b177c8224f41879a3d023ccc7b90f314136122904ca0e70d4c1d450718c0a1b727e8cfd10c4110362f6840c9bc715a46f1440d87c2103280ad0150c4108de0fb8237046a0d4c1614fff8c163ffa837c7fb0fd721043f54f7b84ba3dea836cf4d07a9050e7d8853d0286132a835c1ef057a08821fbc3df07ed088e0f78222a09b07bc2f7904ca0d30f141d450198bda4062833c119010d3dee0fb83571ef5419603a8f86a0c7183436e48178ea6205c3105061902e1d4a82fc7cb0111401e03c900689f70fa403c84fb082d400e0319002882b0fa40378414903720ec40d475d90721d72410c82f104103ee05080faa04b007c08a48238bb2137c81247b3909a1ecc1c547718ee2208c3a750358c0240d282ec2a50269416e15b82de8fb31f647d950598baa023282bc5971fbd41561a19028a0a70fa43008443082941460fb8f7a880f0f9c20347d981fa1d7c3ec504f8aba074a3b6c8390ed941361a18222a08b0f9c0249044a073016c81c8088868b07bc1a2504b8c62194a824c1370305401e30083e9087e401a7d3c2c91f4d411e15b8110a03f0f841a685f72052407c3ed504589121012821c48708f214f281ac5d920693ea61f485ff087e3ea27d9c5f31fbd202641d88090b3d1c3e32f86630e1e3eca820c7091f821b1281fc1f7046d40f630084350bb218aa81dc0a5024e044281cc7530f721f747f1503783de01641a2c5f90689023631a86628117022c000808ca06b10d4312503387be00c41fb50318bfa19e2812c3e7204940be2fd8fcc9fa7) (ReplayFast.packedGroup 6 0xfd2872c43121c948b67c287068567011c159522b809e46c27fac5091f0d32266448c36993b18241658ff4991332241268c9ca407180c90142b38bc20acc10a47f78c061fda84ac2bd212a2982914c4570c5943f62ea90fca3630ab48d851fb8b263dfa889c5e52225138e27191faa17f174418990bea44f176c13486288e9b1d643a652258f0a3cb2900c5e32401488e7938fbaa44310847ef521f808a038a90ec4dd0d95486e0979219807e027a90bc24f0115485611f808686af0d5c11852138a22141c20852118ae2077a08ac00d0229483e2e082470c4148361d8920b8a8e1b22904c551077e1c1a903cf1307b143ae03d90eaa21f10bc2e3824d221d48163d087c0a1ff109487f483990720552901c5d50c5147ce8f98c90a06318d4818414b9efa1ccc0a583f2a403111490042638c06098a2f9c5f31f99098e1318626a29717548a586629f6b3ed406151c9809647228ffc5df23fd11fe222847f24031374200511b80b6446a8ffc47f01193f967f28220a3f70cc40b850e58bbe47ea2fbd0e50bed47f62ef844523f711fc2024b5d857a2d728fcc1c107360e840df81a1035a0d7283ac43920e947de02b8082a3eb0e0419951f3992a107c64e51f188d210b41fa44b38b2612ca8f7c3f50f96021a8e9c56b23a54126273833f00ae41228f6c603046903b62ad83c501d94326307807b219147ae1948212a3d302fc0e551e79eda01148df45258ad206e42a38524a3930cc48e451e587ce0fac24551e38d7a1b042de4f0b8ad2465c1ac857e8c9b19343208f0aa3c30f3c2ba819d03c9477e2d685a10d9547762a391d0a3b70f3c0c781e0a3b315d40c881e2a3af15d40c881e483370f3c0cd81e09eef151c8e88f770b0147562f19089080e03740ec51d383be0a863bc857e853b0a841c3829ca3a30eec05a81caa39f10ac2148d809d7b3af46b6842f1d7d3c2e7858620a39b0f2c38a51a58ac646928dfc563237d472e0b18338a34f0ebc8d351c98bca08628e1c5632385471e0b2904ea3670f0c8d951438ade45b237ac71f22860ddc37a51c58aae3cda8e1c163237d470606b8f6ca37f0f2c78051bd9e0e1c7a8ddc0d703a546e63d787aaa36f15147b5480b84f2202a8dac0730461467e27d882f06b9210e8cf8842a367058c0e851b18bc208528afc14722bd449e2ee91270cc546be2a687068d3f1a7c26551ad8bc2084a8d5c5e50bc21c628d4c67b1de5469e13c829ea34b0f2c7bf4fad8a9a3eb28d1c3cb03a944761d7911d23431e7c3d6829f07120c5a8cfc7ed09a546761168ff2a33715b48b651999e1a465e2b4913ea32b0f1c06a81d102ae058489b852b011e00a47f49193825202aa8c8c56f231f3c348b640c781a2031a8c6c37507ad462e1038332a31319c439040c7818e00a28c3c2f5066d46162988490a30712348c0c5df080d1f1e36c87c6a2ff1b440b98360a2fb0ecc7a58704a2f715c489f517987ae45de79c8706a2eb3c9489f51738aae3c0c78080450196055c014477b8f621dea8b5c3c722d545c626281448fdf1ddc3f748378f8a20da8b7cf4b22a945b636a871ea2d7155c89b51698c361a3a8b3cf6d0ac60ac47bf516582c60cda8b1c2070669458606a8f6c8deb1acc37a515f8d460cda8aec21d069d456e06a81d0a2b305ac19b46f38dae186c3794f698ce23da28abc7b90af545562a48f6a9ed33da439051538ae61afa89ec3d12279454638f8f0f03bd453e3058410a29b3ec4365514b8b5618928a4c84f107e3daa8a3c5490d5e1c128a2c6f522871d0442844d789ae14f28a0c6db0e3d44fe36b871ea27b041c7d747f38fe6215289dc5e5042544e622f853ca26f03540eb5135809608426f8c1731aa71b441af4d2b8aae075a694c0791f1d01966f88d2b00ce01946944d2b9be2354c0318d2a9be3015c02c805b1be144ce2ed913180820852897d0e10f0a022a78dc0711e3544b62fd8220a0d31b2c36282f520d10c0609f8300a04b01c481281a0a257171c017874b0e923e543c78419040a12541da82790f49044e044811301151e962f78059092a088c176838b0f4a0b02892c4a3224944a603a9074a147133c8515017867e405a169c07305a5449e2d986ca905309c422844878092121c202459b808e08520bec7490eda1e3c3a581ef21be0d0c09b859b043e20a40be5125a1620fd2823c445208d44462f39110a213012c884469d8d3a0c02864c5e7009e4322891c04b0bca0cc410b51218092100a850c4332141447e2f3804f081144763de83d8a23717b4213802f0b8e205a88cc0310111445e2d985a30d9543e616490f8a0cf00ac02a9066a22b13dc219882ea22709941948216a223013c203510f805617ac08f8685102f205c04344ef89e213bc29e50bfa17e08123a7c76b0e9d443626f8f9ca02b17ac80a510b8bb2111c4015089809a4222401c0491005432e12d90caa21309ac2ed9107864e085a881c30f22053e4603c8f90a20b174c1fa443b8c0210ea881c5d10409420e2e99082a1ff17cc87f5101888e18a287fc02b023e3f3231dc45b0c7543f63008628a1f70bd41af50f982560b8a85fd0bf02a943de2fa8220a1eb01ec11b4fd58bea016408e82bd010e3f5411050f382620ba2228c4510c5910ee21d833c8c57180421f862aa1e304ac08850efa1da08dc2d08217042a0c6c15182c30752))) (q (ReplayFast.packedGroup 6 0xaee3d78f0d0f661b5c15d871c868f27ac36b83b1068e072a14cc0b503721eec3de87b30ee61e7c17581c725b20a6293dc3c124f60cca057c0af18310a7e31e829ea46748cc10251a7a40a469a97ac37913994bce9649244a5d31cac716527784160cca799c20b06712cc63b992e9076249143cf83c51e662cc436180b524ed071e0a3816b0392071c2a580b5167d4bbe3cf8773078a2d2c51692ef016a4ba4361816b24ed4bc61d88c0320da49128e5c3c123954bbe5a5925f18414ba62af855b1e654b6e1e28b07016a497c0e38b73028e1b0c93bc719067218f493b527d86e24b2496a51cb856a1c2419c515f82ce0cca799c3b1254a491492f8b309be30ec492240af815e0df45e2836707660f643dd8f0d22821ef441f924d1822140c6054dcd822e0b9a47accb71eb90d1e28a871e815f0d1c05783b307b61ef441f8b391f5a41fc5f748f38952191c30c868e8ec3492c319cf0f03b90d3e9258df103b90d1e05783b307b61ef43b9927c84a30de41ee40ff83f64ac2057c0af07660f6c1e08163255e1ef441f83b317de46bc60b40af8e021ca465a8f3323963ccc16b83b307b61ef43b987bb1e1a3c44380872907820a2c79982b701fe38b4128836f17aa280c54088f311ea15441a79203039215c49088f1d006602bc0ee80f30cda09f409b873a84a32b3c1a38a4081ff0ecc1ed87bd0782457c1d98aef07b61eec78687bd107e4bbc96d87c10f361dcc13f83c105160adc0fd82f7143615441a792030e0e18cc05680af0c7a0ad413e81fd0ec224940ed82b702164afc6e6811901fe017c12852d1996a472e65b8f40a30b1c1c3a292029e6b149c8c24f33822e0b941d983db0f7a20fc1e08f3323663cd4155853f25a2472a799c11725d20ecc1ed87bb1e1a1ef441f92ef0ee6286c7998f3ca5df1a8c3828f2f0a2a4bb689f8a02a5d714fc79b52e987820bd41d983db0f7a457e8af8a1aa5cf15c4953434986920afa83ec18d20f94ab61d992ad07b54b96034809ea5c74afc71652e18c8e09e414d52af81c24aba799c1471e653d3e3de83da8efb3d3c3be52df830e45c293ecb3924fa286a1a7c7bd0f7606e48af82eb0f650aee1c482bb069d4b7641f8706a577070417b8f3e8217042c95d52db841a059c19c52d983fa0cca96bc0f525214b56501924517794b4e4f5924516c54b463518704a53f3c64052929ea59f1b1419b52cd9ef2194a965c15d02da00a2964cf4d07b54b1e78983daa58b0de452052c39e26077a960c3711c594afe5e2836f15dd3cce7998338a57b39bc73086811cd14aee0848028a573056401452b78d5e39ca350c2f90d4122e645b88b90b794ad63238b30a56715342a88a12a5630bdc01452af8ac20762955cf012556075a85bcf5d216e0ea2867c047219d4ab63de883f24994aae02280e6a553075c78080451fd54a9e07a81dea54b288c9228bf68dc716942d086e2a54749ec19d52a1903a1e1a141c3a91eba0a0c2de4ae595ca49144e6529f83ca3c6494ec07102214a6e02484088907158472b848303ad4a6625c8e569ee701b411843fb87f63dcc71e529787120afa94accb51e814a4e0b781d8a52315bc0ef528f8f7a4a363b99244a5170ecc7d6928990921f141ed5287879e0ea2942c3d105a9430e02390c2a50705ec2b781dca50314d4245527f878205bc07081d8a35f19148d7527d8aa2474293dc39f05691aa63548808a4f30ad413f82e6a4ef07f414e527581720a7a939c3c31e0105f6031817ca24b12a48925271883a10323f2c41d0fc943be12b90eea47b108c91e520f8bde483a87ac60f21e91f6603087d8a02b108c80a50578852415a8eac5e323a948fe2e8923ea443016c910526f805a47da8a8c57122a145961e19164a2cf0f248b341138056044a8b1c3c122c543a621290e8a2031764880511b849a446a841c0352105406e024901a85e707cc179427d83e209f28f4c3bb23d1492e2b8871ea4070efc9255105807a44128f5c261240544b6033912ca39b17948f550a38076428a89bc3c7226d428602690a0a1db0994876511580f244527ffc3e91ffd3cee1d98f3a827f0c8c09f50b38bc642ca862c04f218944ce2b191cc84db09b4899482f80f620ba7fbc04f1fed49b62a1849f0b0147a62a791e8a4d7153c1ec8f4d23d149a60eb91e701cd499e3e28fa0a2bf0efc2a88773107e07248af8f2ea4cb0f140b586c3066d498e1138ff2a28315b48a05261875e0f52326c6490c994756200856123a9497e2a591d0868f15c47888f0d03ba0d1c38f52458a9e491292ec5690afd45ce1e39172a4b703548d9525981ae471a92bc567101d13b627681dc86933c34390871d0a420d243d952558786075241cc0a1006620e2929c57f24a30d6438f524f831e0f3c1ad524d8766451a925c551039549262b081d6a48f197438b5245816e072a34ec04104ce46c209fc13f0d39125602c8494a16701348595243807a174c1fb4fd38bba3f4a920c5930e4548fe189820488ff177c23f523d80ce405291dc2bd069a2d5291cc265066d3f467e882209ee7174c7b950cd8ba600f4866484d80ce21327b9c03d1ee54336851831321993f962fd80670f1e3f9291bc03d0ba63eea12dc25b05653dce1fa8f731f7548d68709233a01a1e2a426c5fb109944be2e9912ea1c3174c87052318f061db40c1522f8b8a) (q (ReplayFast.packedGroup 6 0xf6a15dca99030306040578b9d16da0eb41ed87bb1e1a0aec50192ed06ee14840c242bb875a06e41bb8bc5030b0bb415d41818e5627d2003c185000e06024fad335015e27d41e49247172627ac5a98b63076e4a3c9934b93a66a27d496083c9248e02bc5fe8b93248b0ec49794bfd8792491c1db83db0f761ef47868773248a466c8f08bfc9ec30ec47b049f5815e4d0c4fa8a2f07723e8435887bb0f7a3c3441f927d0e094d0e05783b107b61eec7869343233647845d3534387620f6c9a0c7bd107e3d4460c533fa63e1d148aa533d9e7a1ef215fcf3d057d4cee5b68671182d4cd699a8b38a6474c8c3dd53398f764cde786919aa66702bc9998a78a6633c4478692111e3a03bc99853358e562bbc50d933507760f6c3dd87bd1e1a1dcc8e885150e3e1b5c5e25335815e2e741bf83771c594cce2b88f1507b603bc3dd8f111e1a07749258f1d02e61b443358f5ea66319ac16a532f8c0216f2996c51523114cae1b88b86833b0f3c0ce5329844e3d7a93ec515227e466c93e8a029ec33d843de932786ee0f6279ec3bf1e791cf617d9262829b05240a6873c846b476c0c78235249d4c962ed8216a6473c4490853219ec6466a79ec773107e3cf41888f2ea63f0edc2a5815103914c762d086c6a637093475350c7809e431a3bdc17b0ade0d443bd81dca63301a4088531786de0dd45c35315808e436a989c02100260392919d2331c494c46023804506653cfe36b8f3ea5b34b643dd530f875e0a6a91cd23906754c3636b9144a617013419953099fde305a8afc017001a039a105c20b22bd4c1e2b881dca60b0f14361855b0e31426601f9098a6071564249853509c94c061e19300a4ef49dc0208332a603058c2cd91b2a5ff09146ac4c038c9e300a97ec285019a421297dc7430d1149de19992f10429469e2f08660869715c4925834b03b940fe304903e9a6734f469982411a611fce8d392f889d71fcc275416d878605b493b52f9875e0f6a97bc6d10de13ec67d886c49217242c48680288b374bc42cd8332869f15c47888f0d069d4bc619985e5066d4bbe36884fca50f0bd494352e3822e0b9296dc0f522a14b66786924a86931e8c1a44f3382ce3cca96acf391e5d3c863388f212311383623191049aaf19c4160419d8aea06740f44d518c161b7a6a3c8b9145908d611a835e9a6b35446a3824b1aad2b965728d351c1a091c71252d38e56459a952c72b01d94a4e36c84bf09db15bc276527f8e563dfa93ed1e1144d49d602c8222a4cb158c7b682b10e3148ce1208e0ca33b064c8ce420f8c06083a8e5c2ad06691d8636881730ec1461629880cb015545a636a91509e9f0efc79e4f3f8daa2f3a6e6c41f1add36ce17a835a9aa70efc2a8918499b307940388f18841f189c1e0820e979b1b1419a460d8aba49fa107c20f0bae0cd211ac60d00e608d25a2c6190d192cc6265853c8c6715bc8a0817b0c652b965728245048634f2572ce13049e34ca18fc31f07512a861258dfc942701cc03b8db2917319c49738f0f1e390bae175833a910715b48c446f387a23cfa372d24d18151b062ae929288db1b440b98364868f15342338706857f1ef47d0429987661c120e3c6e5196d02be0e38163237e02ba0e3c347038e0e0413bc11705d1071e1a380af038e1a2c18183db0f7a1f043cf87b515424bbc3b187431426277432484a301721a3c090812308da0a742e38055005e10b41269232838f286c1a3868b015e0f6c3de87730f763c3415f83c50df6071c37982f5079a0cdc35e86c10e561c5c65a8655075209dc14c88b9233608bc5a281971fe51bce1a3868b015e0f6c3de87730f763c3439580ed110602d459c42bf8d160afc2af8f4f0d161dcc3cf8aa125de4b4c50989dd0c9209e493a42bf8d160f6c57287bb0f7a0bd47888f0d0f461dcc3cf92ef0de627ac4ee92e70ce209e44de82bf0436493a379c2f524ca4b6c97386710de61c740c783cf1aa52b9634583db0f761ef43d192ef15ca27ac4ee8a030ce209e41a44ae587b61ef43cf87730f763c3496d867123121c7428a87750dae2c92550c7730d16071c59846f394aa497c550468b87620ebc4ee4347815e0f141a3836707020df4395924707ba1a2c3de87c10f7e1dcc3a1874123961bcc35187130c7a3fbc8b489cd07622b92441c1cb0a2a152c38f86d717990d1e6e682d71b9a02bc1e2872b248e0d1c0b5814719b20bd48b18e2d25aa18f432b927d0762220c44089eb145a284c8f184a304563da49278571137949f61ed927d0f761ef428a8f0d0ee61c8496992a50ce2152c51652d58e56491c7bf853f24fa0ec44f592c1945a4a56338867b1cdd49f61ed87bb0f7a1f0478687730e8607249698a2d142619c4251871d0dda1a3266cd2c119b137363958cb5015e1bec6e68f4125c50d1e05786fb068e49f43959294a4fb02bc1e2834705ea0ccc1038dcc868f0d1c16b92bf25d1472e50183b125a91bce8e583b10de627328e5c6f315c91a2e9788a2c868f02bc6e6872b078a081c199924719b20bac345834699b3280c5de83b1248a49f4836434786e20f7466c87bb0f7a3c343b9834705760ec44038a2c8d170f141038333073e0bac056927b239618f432e868b140602dc5de468b86e20f7466c87bd0ee61a2c4f583b125a51a2e1ee87c10e861eec15d83b1145a284c25186710d15) (ReplayFast.packedGroup 6 0x4ece2f685ef19794ec63748cd4a75f33ac6708421188948b62e285c319c90966036804104b2027a7efc49f0c8a48b2000c41d08c6172c7ef800107e94eb63418631052e194a7e8c5ef1fa137f6699824d048e37f21eac47107a94e6e2a2939aa757150492e4de38ce2378a9d4c56b1f554e9e1de864724594e961b883d4a62b0ca498a47858f0a440a1cdc3a107360d6a9d1c0a1057a03f2867c269219d48560179214a7430aac86250cf8556433a7edc5fb1fb54e7e1248d84a37b4b2477f4bf98ada46f47d043598ad616041ac924a96832d043278bf8a4334da490c52518ad249429cec64915714a8e1e0820725454c8e99183dca7370ecc92e82f90ff6201441f87c527330a6437583d8a2b30bd41be9158906720cc14c53978766191c8bb92f8a72b1d0c3ff539388e2160a9c8c5790e554e3e3008410a71b160c9c5c471264d4e261ac8582a70f151c4a25385875a0ddc97d463b8caa18ea9c1c57927031cac9234843a2aa1adc421537f876e07229bec7c507b949961e492648e7b0dfc39e42bb8ad20aea84cc12d21313cce1c08f32a5bf056c96f52b38a8a4aca91fc039247d098e2eb8262a6f700bc70047a5848e1e92895c2472255052e1ef814aa3430ed48d0522d8a8a48b28cfc079233d4dce1d8937298f315a463c857ea6d713dc9b54705877a1c129bcc3bb03954b761d992dca6ef005c00680eaa6eb1b741b05373a0da072a741c1591d054dc626e8336a6df03d48e9536d8e8a3eb29b5c079082d4da600b800d01c54d9e30785bca6cb0cc49b14e77891239da9a6d34d08054d8e1e28718a2af455c42a5251a4a216029b0c5690e3d4d7e2b48faaa6bb160c23883dc9b3f11a46cf535b8ac61c62505c5450a8e282a360c3c30d81057e262815ea50f06fc9435359a2220aac247535787da16e42d786df09f94d5605693538762072a5afc5430a822d7a741c4c71d054d462a18541132136fe6df83dca59f065c6d944c989924b3a934cf9708023e742f18338a023158c7b680a524d1199e2ee90110ccd4d3e2ec84069e273c4c97c4a0f8a8e150c2a08a0ea69b013c9a6526b8dae2802929c5430a82241a598c3bb24d50be62b4925285ef0bdc1d182f916614b2e1e180ff066e0cd40fa92caa623357c1ec52b983ea07dc13a529ba62203aa919ca53154e193c54750d381a600a20afc2f702bd3a0e17b90d29cf715142a1899489b748cc6ff44d789b6135a141c3c1050528962a285470a82289273cc0452571389e6ff82971c4d177e2ef84009cef177c94d4dbf86f20dc451c4d8f82ce01426afc3b1075e0ecc4ef4d259a4a357c6cf81191a75357e08d811d1a4535360378041013d34966df8d8f023e3492150c56b054207726a4c5670afd34d66a68d5f1a9209041268d349abf353412782451a6935266a482471ced35366a68d5f047a092469a4d5f9d0608fc6af4d4d9cf639e41218d4ca69b0f04024804d25454d2e17b815902894d262a2854315254ac61e181bd1eba4ac41d4534789ee144a9a2cf3907b94d0e2d685a10d892f360fa81fb17994a261d992890531492606b9248979b16ec2d48bcca68349341d98f4aa66716043bc81dea65b481c0ef531786e2292a984c5f520052fee2a285430a822fea978c52902891a6619b8699259f4bc49674f4da3d23d3497c52fb9e4a466a8dcc5b90b4e1b2a18bd1b9062d4bce97d88529ec746247b191ae845b064c1168360a56f075436552af8bca1b1a91ac03124694a5e98b8acf06d22b0a8aec0db02c2074288ed1bf02ae4d1c8ed4373843a0dcc94b915c975b08c47b98077036d2dce0dc81bb13792d8e2b0816126911cf60c4873c962f3c948a04703878e4aba129c08104a506060578b9d03021c0c08b93428e0706043819247022e4c22381c3ad07b64d0450d4181830209da372c6470e05060611d818116c61b9416b823b16c606043729167015e2eb40c080af1f164a543348b73256e2df2372c0af24fa0d9c9718227162e4bcc0c786bf23c20e3c17e83610a4e1b940ea86dd23be1c5258bc0af24fa0ddc58b83af26651b96057927d044e3ff460c86e506ee4cca372c3db0f7a20fc9a284cd0dc92eb61bb8bac96c72d8c88e916703014ba61d68316a23b02bc5ce818116c6469431e83dd0f7a1eb489986a3075a44741bf92e896c706049a580af173a305c60c83ad07ba1eec78687bd107e0b5c8d78f0516c64cb47b5534b815e2e749a58c191e8a2ce29a5c3dd0f7a20fc3dd8f0d015e2eb46168f6b0a2a44fc5ea837f1c5944767b691bf015a051c18b911d05da2c929a4c0dd03a54d1e8f3810aa68b4bcc1c781d518154d0e7829308a66b0ac41724b5796a60da45ab452187661c1a0c2cf0d030a148489f4fc58c163f12931c6691ce51c0e35887028ec30f34113857124c61d841ae429b8f3e0e2c183829aa5c3191c1de883f25c2146c38352e184f20ef43cf838b060a4b8295ac67b267639ba601cc03180a2d343248c2c9807300c32292b49807300c5a552478792491a984c4b92612395a995c3c907514bce113837f249d4bb62f186caa583178432f410d8042006c086528f8ab214f423c84e483030604577527d86ee4caa6a3c4bb1cad2ff62d885b70ce906060c082d726690aee2b68c108303060415d89eb1a8e26f25c9c3ad264d0aee5b682bb25ce3c443dd89f58762)))) (q (q (ReplayFast.packedGroup 6 0x311c6258c310bde1e346248631057a089466acc85189908960f78693069a167c3cc822499070cc420d8c83188a01bc86b80030662320c622841b00de01046a683e9074a14e41d1853703ea334e10a81ab0362051401480c723250cc60fa85db0661320e215841b000633dc6428d070826320c6699051197e0d343c68cd500ea3e3c0958507097533566348cbf074a0e7468182d5057a2d52669cc85073a0e8c3c08364999b015c2074cc5806242b240dc6ff0dfa0fa49b346a990361aa4328400384aa000a661c6fd20c5000e1328002990f1fd46618c850dd23312642c6fd18e131f637e8d5098ef1fd46254c718c1613d436e4c5f8b8a10b4819467f8dfe19fa3fac6fd0df60ca49574003800609a464f460580b204649d1440d8daa3482198c6ff0dfa0fa49974003991e000c1338605066230ec2068c3e8f2b011c15585e9824e3faa206c267081a310427b8c770dfa1fd2206c5ef04ce08ec20f86ed189a103482086ef0dce312c27c90a51891103620f806708190cc63028c8f000608ec37e86fb03ea1bb437787950bca1b142668c5f066231b421690330f921f4c3c7875318e213e437086dd067e17a43059275197931c66628059081d31b637f8539074e14cc2968ce719ba0fa47e24c5f8b8a17040328ce28663109c02d823b0006181464786ed0dde1e5437e86fb255e0cc42f286c5099a317c6368cbb005a417c8194c5f884e016c376823b18be17b466d84f9202e1b8262fc4cd04761bec39184ff18be0cfc3708cb098bf40a43c88f7d2066324a3cac6fd0df648b468e8d1f198613e483880590dba34543058cf1202a490467c4605991e18142f38c852769181663e8c71276e179c64786fd0df6321c302879504760e541d18c5f24723fdc1558ccd084e40e2666c02b005a313a62fc5e7009e137c2049111088a317c3778cf898bf109c85788110dde345434290ff241e317c2448d10990f323c37693c50bce321637e86fb0f2931f62f38c8f0dfa1bec3ca82670dde312a271c04f09c531c62f383e704ce323c37f8539074e14cc29681f518e231047e28c778dda3132638cc7118ee01946764c7798e2323c2f383e70dfe14e41d385330a5a07d47e280650dda399a638c00318ee01e46384c778476323c63b93b70bd2000c65e80590dda33cc63e88110f1e088c19f902698fb483c20d86ef222213746784c77a76e019463b8ced0d0233bc30293ba98ef4edc2f383e70dfe14e41d385330a5a07d47e286070dda345c3408e6698e313dc2198f8e98df1bec3748cd509ba4d0a630c02b023e021a425c6fb24811fd630586dc8007099c11d839d07460d6c1348003187a32e466785ef0fea335c6308c6f199231dc37e904100ca212c6388cd098ef0164639c8150ea2103a637c267187a09a46678c6100b21bfc29c83a70a6614b40fa83e70bce3f14665840d276e1814669853303ea0f9c29686ff0a720e9c2f38fc51996013c1338c3d04d2333c630823b0dfa1bec6398cd518de081c9574c738bde170c91e8621199a1a048fe8cd098df3fdc1ca86fb0746472426e869898c310b42138cc91996182c9db47f584ce000c61e8cb900b231f41348ccf04760e541d190050f2e1d443fa8c61083610b42138cc9199642847fb9371222131863748cd5239231bc62bc02d01111fd61348003199e32e411d8c7d200a1e447be8267187a0ab41558cd118ae318466487f50836444426e93b08feb170465c8c7d200a1e3c40886d10bde1fd4310878d18e31a046694c61805617048f84c5588d20fd2001c269000630ce37d87251a191e5626e86c480071bb400140658dfe1bec032478d8dfe3f72373c6ff0df61a046238065855a469a001c26907460e741ad826704761bf400180651aa23132032c6fd00ca3544662406580b201943058d07190e41343cb8751081e339c630841b222213749e2440f885a4462032c3e90dfe1bf40fa85bd0bca01943c693c480cb1bf43c68d06800709a41d1839d06b6099c11d86fd081e4edc00193c9278e4ebc37393b309ce0194213842d19b901961338c331881000e03286fd00061b7c62640038f2a000c62a47958dfa1b7c64340038686000c3f4904d19d5000e37e87950f2e40043a880030112139c01886e719cd315637e93bc881f099c032826907460e741ad823b0bd2103c65f8c3b197a33142138c550e923ef48114c55884e044c0448c55005a0aac63691c92769103e133806504d208ec20786051a0e31346438cf3084e41343cb875118c3044c04486ef18c200b468e82ab239231da207c26700ca09a41d1839d06b618446388343186a320c3708c81084e16842f486fd0df6139c20787d71efa1bbc64286c509ba133463f85c5206531c62f4826904ce08ec11187950f2e40043a887db0dc2139c6398ceb190231048018c710006106c21693cb19b931ce133823b081e106c619842719064ebc801911109be31ca619c41b04ce08ec6228c35083e400c61f8c332797137c88853c9989a33cc2108ce6a78f30ec65e8421197523c636a88f08feb32e463e8ccb0fea335a9e2c6ef1a394f0e67d86ed199942862f390a0a783141c8434cdb99b61bb469053bf89ee34a266fccdf084610a466e4cdf99d2107c66f53bd8dbe33129ddc6ed19e519fe303867ea773168436e53b78dfe1bf40fa83e70bce16f29dac6ef1985) (q (ReplayFast.packedGroup 6 0xc40328fb70f921e3c1d18363197a01ac2058cc10bde0164111833f0dae31f4733440b997a07d41f9c81b0bca31b21b1ccbd00d6019424b8079049e320c66887f518d909b6341904a80d701ac1f98331188209b41458cdd0bb6019424b8079003e000c37f81f51906430c6768c590b96118c62a87cd103a0d8c3418c8086c71bfc37e904b19de17f448885bc80d70fcc64b8065092e01e4035852d06c6320c62343a380ca125c205436387e607d429c8065092e01e400f8003073a0e8c220836309ea212c0d5905108ca31ec5d98c8d069a32c2425c00319460acc629452d80d6019424b8079018f320c67f406b80d6327c6498003073a0e8c063905109eb0d8c0d581b506bd031e03284630d0e3234032849700f2000c063824515cd031e0da8c8e80d701ac1f486ff0dfa07d46228c490c0e16f42f28c4b0dd23352035c065003e000c3188683018e311461f85c10bd6118c0358c2f20ae40ac3e487cd103a1ea432884f5186214b461d82c921d514b661f83df03de09143988c3d0d4a31da27ac683095d01ae0328c3f08c619ac24b807900060e941ce90c30f2a16842f28c31189601ac7c3807b18760e9e16a8b5c80d713d403540c7818e0e9c0208003042a0aac1f981f50a5a0104001821505161704032846315a2207c3e8902b215a00ec0d88c4e874f010403286830c62007c0018ce10b96118c063821521860a2c61c8c5a818f01bc2d0907880cb0e9c063806518651e3637d872480cb0e9c03280c787e6031a032c065074e1e344258d1a9473091c02c8fd080cb0e9c51c8cbd18ce17ac0328681003e000c6268439191e093c56f4c4d80ca170400f8c3d18e2204c31086ef0dda31346254c71987e01942e0801f00063df462a8c2f194e430a51cccbd147232146384a398fea184c4258a38997b0fcc64b4c6787e6332c0998453008219ac00f8003074a0e7412c92e5197a319c16a82bd16b5332e0018c34994f10e466b4c819fce33ba636cd110dd23214733406580ca212c6894c35887a04cc6a6453999c61784296cc3518d90e9e1f98ce9066233dc64083f319d20cc467b83e90dfe14e41d385330a5a07d42f28fc50fea4f0a640ccf90dd2321467d4c39a59a31521f9c3f318de326a1f9c6ff07e63f9c1f98c931872118c2328c6f00f2000c6418c5d1eca430a61cc3f3192631bc03c8c81190633fc61c8cbf0b96007c0018f651fc6430c3eb8c5b1efa3152640cc6f00f22fc4637807919061bec34387251a25102e03c8c8280c3018408d87e487e7329c6378c9300f20fcc6658c8319fe1a145f88c6f00f2324c20583f3003e332c6418cff0d0a2f8422c80030a5a119462e8047055604b41088f3701d10fce37f86fd03ea176c1f985bd1206118c23280030dfe1bec32f8c8087e7176c00f80030dfe1bf437d86030cbe332c6608fe30fae3df48618c5d006e11941f983f5099a173c3628d109997118c664c68317e112be233811b095d331e03090549977142c3918cfc98ab00dc62a4c838dfe1bec9604c81a186317263fcfbd0bda488262bc05b18ad31be4258cb6989b093c1228c8d0bca1bf437d8c6f189a1b142818cc298e3212c6904c6f88a604cc12c4c398dfe3f82569c247198d2b2e0259106947334343748d1e8a6f090c81b43958ce22f82063c84b19e9007e063801e83d317f43144079800614e4296848d0566122a00fc01f193d01ae3748c4c803f01e400f8c97084e30e200fc0790006010400f81e9264a0e54675806d00d6320429b8cbc872b000c0f490c700824c9400f806b00da0e5420f8c9e872b0e741d18ce1197631fc0da839519911b9e2488f9683d301e40f486e7018e33aa373c01f00d601e4640806d197a000c29bc39d07460e540da8cca872b0d9c122834306b62b2a0f4c01f073a01a4299806b03d201b400186fb074614dc20f8c6f06ce0d6c5698a39072a0e8c3738c7e95a70e541d18cbb0dcf06c43734a39868609145698a390dda492c933885698df0e541d181b503623324373d00f066d14de64f80c78836000c316401f808201e420d8003013e007c1f385a70b5e085c099841b072a0e8c66f8cf1201233ac670841d19ed007e001841b0082027c29b801f072a0e8c0fa81b1036a1b9c063859b04211b9e0018041083614e41d2809f232614de02083a30a6e07d463740798836000c1d28539074614dc0fa83e900f21b9c0208d4d00de04b409480ab18df00a40d581b10289124600185390a5a48ac9d0849080f301e4619c331186501e603c842f0df6310c9db8c710dda1ba463787f519f2490468f4c718a660fa40fa852d0dfe14e41d385e71f8a1bec67d92411a41310e37e8c3518e2339a61ac6ed0dd233243fa8ce495a318c434086528dcf07d403c8c3f0bce14cc1f4852d0dfe14e41d38fc5189a0cc4622841b222213743748c4a80f30fa437f83a50a721bf41d38533073a14b41d181f5190610b466d881b1f8a16f430386e700f201d40378c3506ca0b546188c3b189a48ec62446e7990610b40fa8cdb1036106c2148cd318761bf437f83e90b7a181c62485330a5a14e41d38fc5189a310c001839d0746104c61a8365069a1b9c30f8ad099a707d41f48003074a14e41d185370082334c6a64cf1836206d419b4cdb990610b420d8cd78bca17842d085c507be0cf486b805300f201ec0378c351876) (ReplayFast.packedGroup 6 0x23c248ad1cf1d7924062b0891490f3151c1d893a88b6b035c7b685b490d3151c2a0887890b7216c43484a71201216e25584a510b52b762b5889295a706f42b08f48948702b49bc46c78d8e4954362493987d215d40c891e126ad24de3598f46926341b40e4486782d6219a3f7d31f0fde134a497c37707663d2c7b5491581ae12322dac5b50b4e0fac1f3856101ae124c89b866092230fbc718490d87961b1a47cc8370df107661e581d891bf157427248d78ac246ea433c3e707da1b0c2ad84e490970de47124831884234f240dc6af22f91dde395818087730ee48b7467f8d5e19fa37fd19711f119fe35888d68bef0cec0d98334881b16bc2dc892f0dba10322f2c7fb107e45522c8c4a10b0113ce1bc92fa89af1b5448e434787a2475a188c5271e0104be2fa90de806f41bc2684027926e1acc472402387a23c6200ec01d0a2223ea00ec3e9003900561f48347002a007600e80270046325420e8590804f0fa464b841f0dfe327a011c84b1062164200ec3e710cd00561a383e907ce237c37f80151c5e38cc2138d37003a160c3fd883f1e5e06d43778e1e803b00541f383e91c5e0d1c46f86ff1c66109c69b8e31003a04cc40d401d802a0f9c1f48e2f068e1bfc71984271a6e1c040d88dd7003a06d470f401d8606169c2dc83e706221b1c71c4015868e237c37f84d70842107c7268d3d036a389400a80ad025e480c0d887730eee376c3fd88490b063cbc188881a802b0d1c26b841f11be1bfc2108d3d036a38943808027003a00540118da1006e13cc48681b10356376c6f481370bca1fec2c1881b12160c0c99f85f71261179633f8f3d1f021792486c34711be1bfc26b841f084234f40998e4c8bcb20fc33f8f2f0b9e0fe2279c5b50b4e1184234865f1cb1135e1a386ff07d239042168d3909ae06d471044d7868e0fa437f8e41192e0f9c8f987010b4e0fac2dc890d0d8a135c3768e4909e61792486c34707d21bfc72086ef1c8d241e793910291bf0d1c46f83e907ce241c71784231c65241e20e84291c81237e37f834690630fa41f38e3d083a392a37fc41b0b5e169c31246e7885a37322fbc7010b4e16e436383eb07ce0fb42ac84e50926051c31e86e71e9d172e9b691e88b170df4967438b83e207cc1c543478b1624941a385918bee326464d884b1cad162e1a385830b22240c2c583e70ff61dcc41f867f1e9e480c7979209028e02b4351863d260624522c8c58b0b221fec3b9883f240611a49044591868e160a2c5c3470b16172c38087228b171bfc2e583e70b1616446498c911e911bfe1f38e308bcb16bc2dc86dc868f23ec2f2834707ce1bfc418893110cf324c71e8c911097163c2c48f4890630d1c28589248dff1c042d385b9099a1b141f386af1c710d1e2a886ff068e1fec28488de8dff154437f87fb1062219c48346ff892e24322f2c8fb0dfe125c488884b0bca154448387fb121b20fc90483e70ee6480c056863d091e240a483c8df0a022452425c4970a16212c48345e5926224342ac85e4922323ec33f87fb1062219e28885090d5e125c2a883e907ce237c433893908b2184c36a86f091bf1d142bf4867a67e026c40d484b8aa6179240dc867015e237a3fac4671c691d162b3891c868f0efc3b9883f068e480a37fc46508c6354a373c745241119fe3b9883f1e9e133c79745f78b2632d42c985870b1a32dc7a445e587d60f9c8f2848d0c7a02b46a945cb87ce38f229cc4550c5914b61aa907289eb16842d5866289230464041440b80aa04742178086874f015c1d343f38b8e18821d3c02f049202221d2c0a102321f621d1c0570bed0d8e361915886630ef432385450e0d031e2e58c5480f3187c30c8a4280d710748588e0c80cb019457e861915b9019630d861f17cd007e01e83f6800731bc00f80030df61b9c2488cbb223d000e001801f2456328c0328497003e4edc00186e727421244035844f0bfa30bc6248467199101ae00f84970922447c373850b003e125c248800327421bec391833100d5019624b801f276e000c37d8065089601e430493a10922447c28587230662031c5698d0c86631a1c68640c795ce119c6314079803e0194225849700064e84248911f0a1601ac34386831a0501ae37d872318c6119c5f84065892e1b9c00fccbd003e183c03d8ff50f01007e0638cbd066201ac032849700f2007c0fa836319c232fc01885cb08c607bc02c83f50f921f4c3a983a3010e090c66787f51a0a0e9c68183a50bea0fca1d3c3e90dfe1bf43038f650b790e966348cbf074a0e741d38d0287e733842e583df07e6340c31887310d26321468343f385a219fa1d1ccbd066201ac032849700f2047408f8c690f2a316a1b1c363188632f21b1c065018e1a1c65e806b003e33147be8813241e0d8c1278c8719710d8e06380650d0e118c24b807900062b9a063ccbd06620fa40358065092e01e400f80030dfe1bf40fa80c70746338c67f803108ca317402383631a1e181c2de85e51a220fcc660824700b21e541558c6b04220474043874b1efa428c3778c75064e33421f9c3a3197a0d8c687800300f621021b1c3a3197a0cc467f81f506c60fcc6604363874601940638ce308ca317465e833119fe01ac018849700f2007c1238fd50f2a31aa063c065092e01e40638c8319c5031e65e833100ca125c03c80c700d6))) (q (q (ReplayFast.packedGroup 6 0x15cc569463ba58e4a9a143c2870c7531ae2a184a1275131a61e8810703c1319e2a1864f0af9318e4028c5d8f8a4be200ac3d10029316e2b988a3020a078a3f8d1551eea1fc262cc56715b911c6238857e98ab466c7838c3c8afb0ecc8bb83da89a712fc2be906f09a524c61d88930802b15cc7d7801503c9313e1e287148fdf152c0a887ee989b00bc11f80592446088a432c18110c9312e018842b00b247ba621cf19186b0e340eb4b958672431498147cb8aaa15cc1e58f011a56479c7d781e5014a005200fc5d311be1f2c00f434180ea3e3a179ce551b8e04746a1413b82760d04179876f03052b762a0857e90733d3c41c920295a7154c25885948d5b173c1ef9237040a1ab432649618c120b2c29682328c6f18dc053845e802b005478d4939802a4b2a141c015050503fe00a80fe924b0054958491d802a39e2451c01520f9217e00a911c821700540854819802a42da3cbc01522e505a600a81688e9f00548f146bb802a4652163c015058d1a8600a8fe88ca7005435d45bd802a16f2014c015005117a62158e0c8b9317bc02c8249005e172411180890b8e43043a545c980b20924017859da01a1e5a29ac2b10bd1116e02c912b10fd09b6391818082bf3e5c22e847308f21184862828b2222431c26f826d08b606ac0af8f9b00a601b403780691c1e38fc6ce8dd91bca36f40f78033026e028408d80c30eaa228c397445b8c5a444426e845b277e06b4257ce411c8e1bbc710445ba18e444413684df1f2e11742398479099a0c0c0af8f9b095e01d422d44af9c7e367469c8dd91bca00ac08f813702aa1d3c937445b826a34944b0426d9f2e11cc136862d095d09b600a911109be13747cb845b08ba11cc23b84790a7614d423090c50516431c02785e7000607d4316859d1ffe43249df86a102be16f47cd860700a601d409a8d2504da3f2469e426d8ca607bc1238e5d1cb639646e08ddb1b4239346f485c904da028401981371032217c39746539c263844217898a8b3b000c71f8d9d1a723904127811f048e10bc7108e0f21de01cc09a898a895f08ec25781ef1f2e117423b847908c243141459111218e06ac26f815f1f36014c0378069123a38fc6ce8e411c8637646f28dbd0142046c2e08687006604dc06187550eb61cbc40f859d0ca524760f7846105160f8448e8de91b82376c7268da1026e00cc050811b21c52476122892508462472492c1b51c45247630d8be0895f3e5c22e847708f2444486381ab02be3e6c037806d00d2383c7088e151b2e384c6dc84230d0e331c7e784ae921b04747e649098096432a47ec255219123ee1338c3491e317ec033912524e20fca421c4bf0a92210a476c0430805239685c835f0461237e01780570111234e16b82d9013d224e44988d3161e191458c48d38c9e191c5ca4893972e2c6c3248bb09113420c3e58c6090ff016490a4357848201640178495242a106415b81171f3d0b2616483568f1b1e3465b48778d660812438cb6b0ce2304a1cac39516b521a62ff86dc90c7183c9b548618762151c42dd2c9039516d62558faa89fb0e7c1c88332881b02843ec43ed83fe0a721f5c0150192434a1f4c015019e3fe21f3ce7725da1c6200ec163231500561f385b510b60fac00e89250dae00540b98197054215044764015802a0f9c20683ed07d21b441f584fd1e6d005600e89250b6a21a400a8add10ee1bfe1d885188b6b140c1f543e787d6007449282f90dfe140c1f3440d881a23ec469840d003a24941d68377271a311c46f84a710ee16d4430485b802a224a2bbc3ad2719135e1be90d887d7103400e8925002a2b7426b871f10aa1ee42bb92570b061bfc1f588768dff0074492801515ba1c7c42a87b9081a216c2c14577803a249400a8add0e3e21543dc840d11fa144c17c85830aee129c4314577803a24942a3854310fe4964484440d8dfe21c400e89250a821cac00a850f0a1221a4206857715a521c600e89250a1e494a37fc01d124a142492e87f91e1a0074492801515ba45b448e43e7803a249492985b510d1009e1d6918c802b009c00a850d124900561f380150762151c92e87f9100a3c343e288710dfe311c9b09327079e063c1b386d121f62392438c0270a06247437d81bf004e156c7a4856507ce151c433d25d231e1fe21f3c02707ce06fc9cd88890df6156c7a4857510fe4e14433887087cf0f9c01347458f8a16e61d893a48b5f0f3c0c7837d21f5009e013801d124a21a449c925d0ff23c343a285af22da21fa2d7c92510d2310a013c027238600748dc85a78e5644ca013c01d127216bc2d385b90dba1c9c3628e751ce623c401382f506fa459237ac6d50de91fb608391da8fc31fb43f043e7a4aa169c2dc81d5121a0f9a624c4ab26b9311e2a3925d08e230f2622c54718870ec4620c5690a3130fe255858287d7125c1f588de987b0ec41eb4c3b849248d261cc569231130ce2558de29863386c73682bd1b8d16462b48590985f093c1258d4e97cf369470282971cc52ece7c28f6a96bb15a47b44903884610bc6b248df9206126447d44fd8a4e13f21f3c3e707da059446f49019ada2d746ba4023820e008a374c46508c6368a1f5c3eb07ce240233fc67f0dd23bdc3758ea68dd31ba43778eae8cff3ab477e86ed1de9009e33f802696bb107c6c04ae79c62367c72748f18dae) (ReplayFast.packedGroup 6 0x174c2fc87bd1a8237ac1a691a1189907362d485bb238a4ada090c4cb2271043e30c886a81cb0394087827710e60ec41ed87bb1e1a45ec448410f81ca21cc1d883db0f763c4444892e7118903960728555022e1bec0fc81fb037e15cc0908595021e0fdc1d483d1079e0b947aa81cd10e50fde08b86290b6216a41e482e90a2206b40d58625257104865fe8593092e06fc2aa86fb1cde0fdc7ae8faf079203bc09043f7822e0e341e883cf1efe0b9435a865d039b0ec41ed87bb0f7a3c343b98df11186243c40388e682431bec7ae83ab07b61f043b1812110fa22ca087c1bf022e1bec0fc81fb03ea1c2438582b51e460ea2072c117039a164c08b81cd0026008407280e30cba1bec2aa83c91eaa14142d885a903f216ec0fd848b0a760ea428686cb0de6141c28886dd021e0f4c173890511ee0fda087c01b0042045c087801305ae09dc46984fb05e61b6c452490587a60dec17346f3822e07ec379862905ce23de0fd81f5034e47d2471ce310dce3932282c589022e004c01080e5090216a400d80250b76403c26e84070a0a132c8218f6f18ca30dc08e8c98914f197415a489b875a31aa437c4a10956243a10ec5b70b620b3c1c681f903ea0b7416c821d056a04b409885b10b5207dc0fa862710de221416a88a6910b398c72886871cb521be2d885a90c4e07dc0fa82d5114e19c444d46b590de19c4442421d843a0b6435a887307620f6c3dd8f0d118a249c78f889091bb07dc0fa8e171c0a090472d48db8762153c0e4421d85b20b742db85b1059e228449383cf03ee23144748671043a385a35ac5b70b524584782865e86270efc2a291bd06264a222cfc6b50d56167a467d1990f75221e0d488dd2736238a0d4c5070351142e1bb837111990e4e9a28f4286cb12fc3f7435d86f631f20d4c873110e16ec2d886dd03ee07ec0d4836706ee0d841ae8173071a0f3c1b2888d11b6466c787930686cb07ec0fa8904835306a462a893c835316ec2d886dd076216a40fb81fb03ea154462a9341119e24c449586a30d62051c46d833906760dec1c688a506ca142c0d48392910f21cc47b8c3d0f763c3444348f786e223dc47786d517f1221e8cd89189103221c9cd8880906715243578832920b0ccc0b58bcc91c3151449748d58a8a23547ba8d4891ab151414c48d18ad62b72467d2d507b123060bd9292917f15142bf48ad875a0ebc456434984f219c41a448b78a8a4a220ecc56303b121ae1ec8837906e1bda40cc88b117e22dc45d88b1076631ea390c7210d0616023afc5b10b52189a363c8cf0d62321233ac4291ee118a62b9801b0042422c0f283d1022113ee2d885a903ee004c00d81f5013e0e4e31482d59bfa34cc709823f1c0509de08b81f703f2006c0108bfd021e0b541e688e8839b004c01080e3248e4c4a086c1170026006c010867504ee24ec1c986a3039a043449c80e31b3209cc3778da0821b043446844e1837a1bec1e58f5c87ef16c40fb85bb26e904360e681ab127607dc0fd8117249e0e4c0fa8ff3021a0fdc44880f511890fde6dd830f1b6d07360fa827703ee24ec13a8393047619d400d833f039a36546cb8d991a461744187802f040a1e0c3c790290a6e36747d48da8839b045c13b893b07261a8c2db85a90026006c01080e312720fdc270866110d6073447088e30d5e191c46a8fc11cd10736009802101c60b940de85b10b5216ec0fd81f5079a0ddc6478dff10320c4c0e68dd489c306f449943f783ea07dc13a85b10b5218921c9c75f118224ec13b823b0cea045c2d481f7002607e42dd81fb03ea008419f835d06b60e4c0718c531b2a365c6288d9920d2133427084dd1b22366c6c985d321c21e0c3c5878f0fa240a41fb8d9d083613ea1c9c1f7127607ec1ae85a90b760e4c37d86c6872706f42d4801303f2006c0fd8021124a0ea41e583929183045c00980210cea369c0718cab1952241401080131276006c08b86751b4e038c49c8e29190e322c1e6810d1b8a0ddc44680f51181322e64380210026006c49c8cab03ea381c7148ca903ee07e40fd835b075205cc0e68ddd061a22b4471888d25f24a243dd851520f5321e0fb81fb249d24ee1bf827692671bec482c3cb126521ae45686b1117d19d633a92e28d9b04646a24675879a045c2db85b103ee07e400d80210d9a043c33a82d48d9b0f3445986cd022e06fc8f0887d0b6e16a40fa886b0cc22ff41748f5d1c4e0eac138872525f64af449d487d816a02b47b688728d9b0d9c08b81f703f61b34482835c8d9b1b341b385b10b761b7436881f703f6493c44581971fe64b6c454486b8b6e16a40fa86fb1916198414b8ca28ebf045c48246cd816a0d9c0fb81fb249e1b34435875f1fe60d8443786d125b51d7e05a81f703f6493c4358173032e21f42b7875e92673d74482c3cd05c91d7e78981dc8d9b02b48d991c71eda1b343af88cf91c61acc499475f815a471c8d9836703ee07ec92780b9022e006c0fa8021190e233c3af8d310232043c6db48cf919e1adc482475f83ee07ec2b0875f03ae068c1c6835a990f0c3c642c6af11a91b3605691b30b5216ec7b691c70d9a16dc0fa8e07052e19847324c839316320625384a5133931f61138fa298f715ac7ef4c7789562a6a3e3c17b0f8d31d690381dc98b7005c0068c5a98e30bd41be83368a4711ac29184d098db)) (q (ReplayFast.packedGroup 6 0x350c11f81a30bb232bc658895f113a047c6d48049014a121c2038405005211e4262853d0e6a20ac724883b0f06208c26e8ddf052b48fc73841a38bb210943158e4880d301a409482732179049622d8da900920294093901b1cce1a1c14a8d4300d2049420d8694824b01a40938049048217bc2e38621102620447ca878f024a392421b809f04de38ac79690df03450a5622d8da9024e029480d8e670d0e09042e380ef195a00bc217920f1472204c40882b71f2a1e3c20c8205052a0a3c3d2923d1c9201d47f6445b81de32b43528d4300b210bc08f910f08b51a960348129089a010c34ac09f04de38ac344d00f095b1bbc73841a39bbe068c6f640099caa0f547364005847600146ef80091ce2473489d832f064238ac93b83f1849e350a004c03b0bd617141ef86af0d4a1ac43ce800902a9001689191351ce20c9c3778e2a8003118c31886850bd610a42e283df095a0004856910507e21f5c002803b1c121aa46ef91231ce112b631887cd103a1ea432884ad0a8a0be233ed08f1cda38ac12f824b1c12010434e8e67089a114c71d8e5508c61bbc738912321b60cbc1908ddf24ee00ec14590ad1ef2142a33bc00d1f1d17361e5935a89ab078c0f08527186911f6202840708fa11cc26a853c88cf119c2e6820325424eb2302c2bd0c0a1e4c896465f86ee009231bc00311f918a62b4916c8ba3000c4844539849e3332285c5c115a1141621486e689c313843e54363878a0d8a241c2730a7111ee2118cc6887b000c86843fb88f618da1eac43d20ed0a6e1da829a87430164895414b8076052a1a6c5df26990bde1d082f6860f0ab49ac42cf876a1b92166c249225d0b0600190ee84170e0410540a381462bb428182c081c30f2c7aa865d01c21c0c89192788147150c57180a30583150457542b98796120c8d2429389560a362c181eba3221fe2051c0350a8e028c7aa86c303d604e42bb89c48273059438140a3806a151c05183cb027207ae2558af082734e4c2c187f91e224a0c97c83db15620eb41b18aae8147273c05180b589564e4a051d2f9138500d62a28af2804b0f542bf40218df64caa00dc2b70b6e16c433c86711cdd004e2d885bb00261b7473a801b0daa231a00dc5bb0b621b7473a81f71c3a006c01283d1079a06846f7834d0daa23ba009c38d0b5216ec0fd81f50766231400986c51ce61b1c5e6833b06ce051c1ec87bd0ee63d3c0b1887280270e34009801b004a008427f80350aa215142a6888110ca4924485403589fe07d470580350b6216a49cb80a308c202d411d81391cc2189420d83fa82731a042be40b583ea382c0fb8e1d0b6216a43138e6104822282051c3d1006a19ac2db85b10b52197c40c92bd05ae189a01acbfd1cde1c942db85b1059e00d411d875f11b900d60d78e6f043a028c69f812d1b4a04cc728828d0252370c05081f51c0a00d4285805f0ba218a465280b50e020e340f581fb05720b043848e6b059a0a4c1ed87b30f7a1ad434a83070ee61e1c3c4878b0eb220b406086b90a9607240a381390676216439d42cd806a0b32160c1f517ce22ec44b827311090a362db85a90a09028e73781f51c0a17440d7821d0a1602d41c685b70b6216a40098021047e028c33b80ad1eda06bc28581f51c0a0874051823f05720a3431440a383ea3814017850b047e39bc2e881af043a02d42db85a91b8604ac0938e511b4a0b04051850588c2119c3318e62858306bc6e181271eda18a410e828d994a0b0428287b281470a3405182cd9f6a3eea160c1f51c0a00bc285823f1cde174431487a3035e08741c68389070a0f6c3e087430cfa370c16082cd024e232c4548da5052e1ad434487830f1e125233ec1f51c0a08fc73785d1035e02d42db85b10b52004c010867d0cef36940988e510cee198c0758e630ac646fc38c90b31c6e118c625467782623944017823f0ba211842af867718961c647318e370dbe396c442842f0816418490746df9e5640d420d902f1c8919f673781f51c0a1b7c2e8c5cd0ba219f473142b9851a0ae444b82db11511b7e0fa8e05005e08fc02f8e6f0d6a1e2c3a884908d6b080c1028e63060e19f63848e6a8cef118409684891a7e38dc11f8c4a8c5306bc10e838d0f760f6c0d785b70b5207ec0fa850507ba0ebc4568f6d237e49241b38335026242cc33188b11ca238dc2318e628a1716dc2d881f7059e385a282c3af076221b227dc49b12210f9e1b892fa835f02d442e41a58cfa3c7a072c36905da4ba205ac0e5016a248205bcf531c3502d605b83af016a039496988b2816f0f6c3e187b9187e249a05ac87303f21bec0d780b707a207ec0df83a907920eac0d2854710b602d445940b790e6069443081a503f207d405680b7016a0fdc1f3888e87ef0ec42b5887907b6046c96143e791160f2445341af81ca06bc9c092e2835f06bc0d2886f04ef151c0e6c3b126bd06be07285b70b6219dc35a872b1cdd06960728920821b0ec48de40e581ca0f2c2708117039a04341e8926505c9043607283cb039a069427083d324ca04320d2c0e509c20f3407291c50a160f2c0ea81af075a069444a88eb0ae245d20d7c8cd111a15c436b867d0e3d069607291c50b760f2c0e685550e3218f48df8f6d015a07541f386b3075a471428585bb0b621b7c0a381f703ea38a471c8e711c0e38641ec81af034a) (ReplayFast.packedGroup 6 0x399c244813505c901a612380710092137c2198445223e392472a80691c1107a6038841b00fe07a4704887f088a395409282f283d304f402485e702bf0994565413d848e01c420d80491c561724704813d02be36a415591c9095904f602487490f1e41343778ded1ce204f485991c91e0a138a0afc059083631842228e548233095c5654113809201346578113049e093471582c11c11044e0888e490bda01c40898e6d0596210412a8e09005e111472a81a31b8e046408b811f1fda36a208cd11b0d0e327473341138222392402d80710092137c2228e55202a43fc2e08da91cee399a088c43300e301248448e710dde38ac0d9804880d317bc017845a809301a472f80491c560444038823b049e092c1228d431c12386c021900f0bce444410a821700da0aa446991591ee501c60248e2b00d2397c256811100e239240248e2b00d2397c6ef900f09ba350c888842718ae4894704411180e239240248e2b00d2397c6ef841b089a350c127805b2032315a038c0491c5601a472f843300e2382488884dd095901de9df8dec80e3012471580691cbe01c43448d4280e301dc0248e2b00d2397c0888e1b00e21722088c4330f0101de0248e2b00d2397c6ef8caf0bda17bc2f58e491c3639b42198637222a20bc84782cb1c1237b42738d431f063cb402b8137067e48c2024c0691cbe0124027c5ed061a3922024c0691cbe377c6578cb10092386c12e81b51a8601dc0168e09009e179c87686370582430c10a8e4900e636a415184271b8e258408c81e880ef012470d825d036a350c0348e5f0b8e09340888da900ee2104736811302be10cc2228e491caa016c80a411380d2397c0da8d43049a377c089842f0ede39547ca8481247e4804738415f8092386c12e81b51a8601dc4208e6d00d2397c12681111b52411473386310d02171c6ef803903da227c1f988131f2a202491f82050d2239c418185e3243901de0348e5f049a377c01c807300f601dc6e38e491bda109c0d188df1caa1d2c2228f95055e0a52088c0491c3609740888e71201e350c0af820311be419c6f68dc714260b220afc0691cbe377c089842f0ede39547ca84048223012470d80691cbe377c91f87830eda04442258113883609742138e491ef6414441790491bd904466ef923f0f161d440da81131a8501260348e5f1bbe057c7048241086a06d46a180590742003c00680491b52119c738923f0f061e2c3c78751044221fc83382b7022e04446e34467874201246d4815f1c1201a472f8241086a06d46a1820311be06b46f6420389ba01a472f8ddf00721d2c7ca8419040610261458e67202639d21d0c15f1c1201a472f8241086a06d46a180591bbe00e465684091b52119c73885e309ba101c21984451c92395487f81a307423182233c05900d2397c1208ddf247e1e2c3a8887f18c2045c72a844521ba39d2204c15f1c1201a472f8241086a06d46a180590b8e377c2048e71247e1e0c3c58f950f1e1d44409822110fe188415b81171cea4cd473386871caa164c823440980d2397c1208ddf0072178c26e8409080e12042198e551c92116e09281a31b8d10d60af8e09089601c620d80691cbe090410d8059084e10bc7248e5500e2003c006804920ea36a420287830f1e088415b90f1186110166ef923f040639c423f8e6680e332bc65890e51cce01c414582971b52200c24081310b4244848af847509b213bc20b4071a1ca399c0348e5f0482377c01c821b195e32c420c87830f0e1e3c40e8221056e10d47368c310a1601c423085a1080910d630386790822168c278847c82bf01a472f8ddf195e32c402785e704ca430c10a8da9051600cc21a841b22223e5c26c8461036a350c12384271c92057c27783411b8e4efc08c80a11bda49bc3a680c2886b01a472f8435048e112a21ac04f0bce09948d88e67218636a48898e7100d2397c21a844b836a350a21ac5c31cea044c3a888150c421a1c72a84318b261caa186c5ef0bd6386c736807b05a3097442042018f02386a0becfb91ce901c6218833c80d3112c034909b1a8501a66ef806900e239542258dc702fa18b20f4d0e71cd905f608e802d00aa08ec138826904c238ac7048e1b061a020c3a5817d1f2a37b410290070b2e39240d1c425121901c62258dc7221620a46d48e2b0066120c6a181a3047609a41308e09061a01c20d1d10b1b52176488081e9207a180c7368e491c36090c30240719c36371c02a910b1b5212443a587491f2a1e3c100820504060a2c2cb8e67044247fc618406980d201cc70d8071034501a603481a39c12112c134862c80d3377c0348fa71c3501a60348d43047e0b447248435105644a421d84e71cda39542fa81a3024e36a42338e6721fa09c47159003088f13dc6f642d180d2350c11f80390bb232bc65882d11caa04ac88584471b52116c73382030f061e3c89682b7097604442c3800f08f9116e223812b1f310b460348d43047e068c2128117024e21fc2f98da90e9639b47ca82d12062080c733407180d2350c11f802f0bb200340388ded0896208c15784071bbe39c42668137217d068e0928e5f00d2350c11f81a304e238ac22d841b084a39244159129104613dc2738e6d1bbe4c246f6445b824a397c0348d43005e016411f80890e923ef481a84379fc639220d1c1251cbe112c0928e5f00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3922089c05900ae386c7bd8dec81d31d2c0248e3b0012350c018808900b2015c02d8e1b1bda218c72440c3803e397c15b82cb092a386a027c01f009e397a030cf7d1f2a4414921923708c2133414586668013002470d825f15ae007c72f8061013f3824125806e80c3027c72480091c360964020801f1cbe012471d908f213220040998e6d1b52371c72a868500c1027e1008009803e397c004824500df06d471540098012382403780718d3a399a037c0091c12007c72f85ef009238ec2e2806f0c42204c7be80c71b5201c47248267025a3532038c0491c76007c72f85ef0b8a1f54037c0091c12010400f8e5f009238ec3438e5504ce23ec0998e49013e01bc7be80c71b520aac8af936920fe0842037c0670fae4152004c01f1cbe17bc0248e3b048201c4724806f102641040618e670d0e1a0400440c3803e397c12080c302fa39c2061c0491c76433403fc1b11bbd01be0388e4900de012471d803d003e397c12085c5195e32c47be8f95245e490c20c820508c20a2c06188110f1e01fc733866509ea105c0898e55205636a401f812d01ce03a405391bf039e13ba089c21b07aa0cf46e3805f022501fe00f8e5f0482012471d85c5007a3e5410284191efa490c91785ef03de01fc1ef90ad0c9a11a432486ad1caa1304178869702661d94091898c81870c0c14584cd08c2007c72f85ef009238ec8208649018504460248e3b007a007c72f82410bde17143eb87db1efa3e5440a922f24861064102904108c2133414586490606030e3598e67224e39c2046c5b30cc501c60248e3b007a007c72f82410b8a01c41378e2b011a1f5c3ee8f950f3208141b69028811b007c72f806720a901c603380491c76007c72f80711caa04cc82a803d04821f5c3ee8f950f321064896828b20b501c60248e3b007a007c72f82410b8a23c44af812d025236a46e3902b204211ea022d0b51cd9007e00f8d4308ae18b4038801f809238ec0228e2b003e10ac046406b856243ca00fc0451c56007c70d8059009238ec01880c31c1208fc13888291caa22246d481111cda3f546e38127023218ac724884d00d60adc73382b105c5046600f8e1b0bea08fc0248e3b0ba600c40f783df0baa175c7338e710bd2118c34186310f921f343e98731103a1cfc32886ab040904460228e2b003e386c0618e0910523954138823f009238ec2fe90ab1f86399c31685a30bd210fc3e48fe51c91030e0228e2b0bb609ac3158e49008a38ac8848ddf04d6176c00f8e1b00b2012471d90cf105236a472a811f1f8639b47f187e50fae1a0c7be862d0c4e399c73a90a30b5a2034738408d90523952022c01f1c3601640248e3b0062090c022859d011901160228e09009238ec20d84211c921804913408d803e386c1218059009238ec018905f011a392406190071bd9030e0228e09003e386c1218059009238ec1a190df043e17d415b8e6d2062399c06390cf1b51023600f8e1b048601640248e3b006202343ee87530111023600f8fe31c35011600f8e1b048601640248e3b0062174c0618c3b1bbe04443a587491efa3e547de9237040a440c14583050616011472a808d087610da046ce710bae0a2c0248e3b220a11849218fbd0f1e007c70d85d303de0f7c6568113011a399c063828f0c8236a4098915f1f2639242fd8fdb0e6212fc3db86968227386c7368c3121ed01160248e3b220a118400f8e1b00b200c444485e91b52399c02290590a6a39b47ea8dc68223007c70d8059009238ec06182432231030e00f8e1b0486012471d8031083610842158e491caa18048038ded1e5639c4881878b0ea239d48fb8593022e12ea00fc26108a2007c6ef80491c76030c6a18e550856044c0888e2b059a382401d8fa7219e371c6d4805501421194042874b1efa1d5c1fa80c10b32052a089cfa705e504460618d43047237b402b80491c7610ac00f8ddf007602143a58f7d21460442061c0491c76007c6ef803b195e10f40368e0923da0adc0898da91f4e371c05084831caa119408d908f1cda046406182971cce47ac20d8443081a392208cc4650ba61d6c3ac881f0f9a4eb48418e67083647aa089c06d02323e9c089411988aa486a089cdc700da395408990531c91044e00f8ddf0c06044c22b90091ce1044e0248e3b083a428c3e48fbd1f6601a68478e6c803f044c2288e55009238ec657807f006210ac0d38ded00ae007c70485d1224601cc73882f30b9e02143a58f7d07ea118c2328e6704b636a200fc1a71bda114472a807f0c0632bc658801f1c563e9c6e3806904660d541a982e120ba0b9a00fc0491c76174c2158031049204641d3801f1ce21d2c2668f7d1f2a17a42048fba82330e9c1248784822706c46a1411184c639c2034c11d009238ec21582cb1cda01a42318e0d0d064232034c7f71ccd01260248069022101c61398d4280d301c4034844d1a8501a602480690223208c72f406980e2111403480491caa04f426f911f1c1101a60348e1b02223924038841b00fe01241fe81251caa04f47048113023201cc7158dc705e611ec7e59216827b01a470d81111c9217b4126802f0346371c0398112824b1114038406980e21114038806907fa04f4024812502be3822092ce5500d207a43a4878f092a0adc3a888150e963e5412385ef00e2106c03f802f08320fcc092828b0d0e) (q (ReplayFast.packedGroup 6 0x19142a6857c8027018442e81af00d206a40c081f51c1632dc65a85b10b5216ec0fd88730036004c1418313110d01a60d78061037a0f1c00d801311e9018603481af0b5216dc33080611cd101a60d7872480c3191c459404f8a8a15f2024cf111e1a4c1c8bf924a808b37243668daa803f157c38c4009826e0174397400580ba028439b4001809238ec00f8e5f0002106c20f8429085a392472a8d43000a1e0447d80b6800b007c72f80491c7600042168d430852395420f8e49000a23ec7044005800a38ac000841b009238ec00f8e5f083e392408e842d1a861e0470d81b11bbe3cb43c1878f21be01da002c01f1cbe012471d8001085a112a000c0491c76007c72f80051a8600c40348e55009e38ac000874b1efa48bc662902b08c2399c6d48e750562199438484ac8003007c0248005001201a422c8e551c76350c01880011cbe102c6e3807500c2016470d860f0089018602480051a8638ec01880010111013e00f80090092001403484591a86000402788150ea201aa027c0051a86007c004804900d21164089804f1caa38ec01880011cbe410434286871cda399c73a80710e961d247be8f950f1e317c09280c300c20b841328e0880e3007c0048049000a01a422c8e551c76350c0188001010e31841798da900ea40ea034c0491c7600146a18031000201a4724805b0112007c72f80691c9201240028e3b1a8601be63f874880d310e4004405786220792022c057088e3e1a002c001009238ec00f8e5f0b8a001473380451caa1a1c23180690cea00ec03f4069803e397c2f785eb00d2386a002c00900de1a7470480051cda423c70d8111003e397c00484411c9211ec7ec8dc6800b012471d869d1c120004004801f1cbe17142f580050c4220447de80451caa415c6d4900b1b8e3ecc2208e48808b114c0044005803e397c0388008800300047338005008a350a038c68500df114c72a4005800a386c11d801f1cbe32bc658824f049a38ac0738e08808b007c72f809f000201c2002c01f1cbe091c1208d430d3a3822000c01f1cbe000470d8247048a01bc6a14001847600240248e3b003e397c0028e09049a350c847844108a639b472480011ca9001600480730476012471d801f1cbe17146578045108239b434086310582011c6d480c708d21f343e787d1103a1dac825865105160012039c01f1cbe38ac33e83f0808b08ec00f8e5f009238ec6578cb1002e0034039806d00f6371c6a18e49049e38ac87680e905560a8c6d48961008a031a074d0ed0422085418d85a10b460b0c11982890a59039e2f082ad2362084c007800d064a0c6c11b82c30b560a24296823080d7012471d801f1cbe044c20740098012350c0248e3b003e397c2e280e91efa317c266806b1c92046408d811d023e39c40738e67018e36a409e8621102a1d440a58e2b0a7239d46f68593268d052e0358e49023a012471d801f1cbe171408c80091a86047c73880e91efa039c73380c71b5204f431088150ea220443c78adf1f2a052c704825d06ae386a0a5c0491c7604640048d43023e39c40748f7d01ce399c0638da9027a099456f413d803e397c11d824f049a38ac98a8e0881cf047c738801f1cbe012471d80091a8600c40748f7d245e118462f84cd01ce39d208fc01f1cbe012471d80e91efa1bbc8518e2b0366377a08ec01f023a397a08dc11b1ce904762f78200823700246a180491c76007c72f803101d23df49178e5508ca36a48568e67023604642308c5f0b8a047473685eb0c4220543a8840b1b8e01843ca8e0880c33e540248e3b003e397c2e282050d6639c438480608237007c72f823b023504760248e3b0012350c01880e91efa007c72f8e55215a399c08c806b1c92317c2e28caf196244a47dc8dc705e639c402a86ef21461abc3598e2b1bbe2fa45c5804f0e1a0c9c40b90f505a9046600f8e5f009238ec0048d43006203a47be922f08c2317c7ca85c50c36046472a84650d0a42b46d48e6d1cce39d415886351f72198c73885e10d66081470441198012350c074801f1cbe012471d80311efa48bc230811c80d7007c72f80491c7600246a1803101d23df491784610b8a17b40358e1b048e0464820811f023a395208fc031224a3f3208ec4b31ce9046602d8c7280d7007c72f80491c7600246a1803101d23df4917846118be13340358e2b0dde39c473a80e71cce331472a8593018e046425e40e78e123f4a035c0091a86016c00f8e5f009238ec01880e91efa48bc2e2825d01ce39b40358e55202a1194856811c80d7039c736825d003e397c2f680091a8603a47ca811f00d636a409290f91b8e0e9415b82e0824b007c72f80491c760a2c1568e09049a48da035c25d00d5047e00f8e5f009238ec0748f7d1cce1a0431880c71b52007c72f80091a86012471d80e91efa317c2e283df15be23fc12688091c121a9c98a8e7081cf09740048d4300b6007c72f80491c7600c40748f7d245e118462f8f95195e32c430482d305a20b2c1198dc7002e00341a9835520aa1f743a9811f1caa049473380c71b5204c415280e6824b012471d8031003e397c2e28caf196218d48d8870f1c1239c41268876823f012471d8031003e397c23290ad081604766d48e67023709341598e08823304c46d440e98012350c00f8e5f009238ec3eb80e9048e185470d87812442) (ReplayFast.packedGroup 6 0x78625583f726be0ec450c40b99826266401b872b017212ac15c40b9806e1cac89991a50bba26641d283f5095606f405c86630b6618e40f085410a862cbc5fa83af01da4e345c841e18df607449af835907c60eb41e68b1501da41a205cc999006e0e941fa81e114a602e454741e18ac60f2c8df83d12552069c0f043f5874a06f401b86fb1332042c070840f154a2ffc0f787f91e1a492c1fa8f4107d1103e01b83a501c21cac8d2840f0a82150c5fa81650831103e01b872b234a103c0b1841985620762207c9990ad216d41d68b9a874b0b9460989991e0a0e92206c1832002002a205c40b0ad23ddc50c440b84ee276a204c72b057102e6255854301721924631926d0a3e11bc62e87e2880b12e41fec72b1cad0fde2a3854314210fd65528bff11362ea2074c6590cae03a21f8c56905510fae30b86430d1d0fa636b8bd086871b5c566410b87a209fc1e383e500ae0934085813d230a3c6202bc18702ae015a168c5431801094e1db81ca806f30544cc82d1006e15443ba8b3704fe094c609403787d20b4401b8a19238a3c146098b9b1e8a2cda01bc2b707ee0d0c8e280371f160fc41f59288868721ec4dd83431421094e7b0855107664a242be83db0d461abc31e87bd0f821dcc3cd92031e9e02b40a38b9b1812143c1e092a317ba0ad41fa8aed03fa0de412943f787ee2ffc50891c5002a2e441d38f3a87ef304c50c8645238a3cec5cd43f597ba187457643f3871a4a7a1f8c5490a9a2fd2168c72505a10fae35886af17450fa69cd8c1087cb0f1c8ae4327864a0c9a1f1c6d716450dae50089f306d6272a1f0c24f25fd0ef61de829687bf1b5c5dd43d58ad61d1c97343a78c8a191c59743a589723fbc33d88711ca10e8632487f2868715c400d854d076615f494483db0c9618fc3dd8f0d0e3e3c742f886930ce620841a1437b9e1a3c7454b43578dfa3e9200ac55700290d562548bdc85670acc203403797da4a2c59b4009806e0022002c03700090d4e01b8838844b00dc112400b806e002a1a1c0370e710c9e01b879c864b00dc39d431b806e1cca189c6e100021b5c5e1431181de05cc845430d8c321bda03bc07715cd0c2e3928594860b1df490842f3a2423e7479842f18b2638f214dc83f0a423efc28d829a85c7042c97e42d389564d7a168c67b059f21c473742cb87ee2182164c4ab18250b1e79184e085870dc475742c185ea08d2159c01109950abe2528b4485533c248c44297a28e3dd456e42958f8a2e4a147c05d01ee09be3b9883f04dd0a0e3fc88be84df00dc1df85511e9e072c8d781370066438a135c2f506f61d82133c3b304cb44fc131cf072749038616b80e084bf1fe4936414d806e0edc1ed87bd0ee61544944857d24063d3c31880a1029a167a0d4c1a91f4109663a28804847f0f2492384010bbe178c3894037847e00dc1f283e30a4a1ef44fa4097812e1cf4048802884970eb49d2421fa5f2092c3dd40dd8796087c8ea825903b1033606680dd005109760b48f6c84b7175c2ea85cc84af07548e3838f071a033c062825683af235c06b856116c6055c0eb40e781ce47640b0815704a900de11f939b006d08ce1e3915a81cf06448eb91d901ce0e5c1c681051e024bc40b4421f809a42248c085cc806f08fc2b48875043e08cc1f283e304b600dc8df8503126a15043f38727196500de2b4814702ca244c1ef83e5006d096e1ef83e5127e46fc8d18147125a00de2a0803715b905be261855d0a021b0c982816f0d82411427242599cee17320ccc4c70332057484b41938312064c0b44257a5be095409e81e08483095426a41d783ae0e3412a81e118860634120813c84ab04140808028849b0f4408581e08497012411382e8833704140cd42418a62021a11fc233124508e630c86f0846f11ac3f084d08467141c10f891a84631b0c7aa4221a5ba213a00ac3c71e06032c78080db0029030e19f86e10185087e1f283e10daa466c2b684ea843b19142be421b8d5e4a2210bc6452411084e1d9939884233a9c6c082431d21080e1018ebf08423b4a101c42d084e3ad2100c7790b0507ee34688251e3907e62aa8718810f05a485480aa80ef01dc04341f782ae05a20fac5452292465a08fc18f23b606dc0808105023d07be2a1859083db1cb472b41e9879640420e8c3af26bd073e0968285015506be1e381d683531f0c3dc87bb1e1a15a42a28721009d068e06c8f3482fb45848e084f52349004e0098c5a802b004c00a416980260fa20afc01307d5052e009891c827b004c45141258026217a085c0130215047e0098168823b004c3a7411b80261aea08cc0130f2d044e00982c68223004c32940e9802616f2014c0130051039e0e881d3071a149c0f240c7875a4d7a061c6d9000102de1e286ca813f0f0c9244013924e2ff4009809f0ce2231416d82d9114222cc1bc83af07ae1eec05b81f703f2041c94240b79e1a07dc0fc889124961b5c47483cd2661027e5fe80130b6216a40fc81fb013e0b7431388a10c3634047798725043a008204fc8b3075e0f6c3dd8f0d1e3a466c38e889112321b5c8f088e8811309e46ab40878dd2366a03fcebd122a3b7c2168d7e80f73c1c97c407795ce1ba43fa407387ba3ce4167407189564e9a035c379103501a636a800080c34c849264013924e004c0d78928802706bc39280128037))) (q (ReplayFast.packedGroup 6 0x186c47c4353826e0d4a169c2d312dd119e3fc84659e1a18a2231c4ab12a9116e36c84ec87bf0f7c0004447864a111a22bc49f275111560938f6c85470a8c27e4389850a106218ac543087d07fe1d681ff261e0e2418a44538a86112e1d68c40853f0a7c2e644479f5a2d1a221c6e100d110fe36a82f887fb07841fe443d919e4e9221dc4a103a110e61d98fde886f0ebc635443594ae193c5554433844e09d220cc3cd1fad103e97c89d288170ebc4d54405a61a465a200c56922ae1c6a1fdc49f094225d21fac49f14390fae7858b2687c32aac7d68a5686e719143248a58865b19143248b2685df2a442528a8481271a8404942258ace0dca031c0630449099e1778c8283c307841334199865a066200ec3810039030e27380c286f700e4017435d879a0d721b9c54109a508962fc822486ab15ac195c54506550d362a283b300490cae1d98518864f151c1d88024864b191429041d98a8e150c4f1404f8c8a013a005c76b0015012e3248f68808f0864025804703b1071e2a181c6863f19c463c42479a8a091c70e4319985e3602079c0f301e20c92189c6b315450c16293901c86033c2c5aa4281850202aa122c4a1171908f607a8b708423136c108824515410846701823d1c2507be10881ef1ac6091c74240938052024c05542d3895612845b241ed860239820e3c49f1bc5037e1e080de82bb14a4940403980724e4428485791906351a063c4010bc60d3201cc039018e0574118850103d9057601c80c70af21cac076815c82ff465c5e0403980720ec42a385790e5605fc92381c724ba1fec41f924d05a6306a0e3cc0f035230320bfc3b10a8e15a40bf85b50ff64a345f8419f89562d7201cc0390af2067c3fd883f038e285c9269381143d071e0cf87f91e22031c01c8579060a071c4db92e713ca28342508579143a12e46248c9906e23d044fe43058072283c78591e113f90bf62a08a16833f00e49d58a16818f067c2808039018e25144cb897d060a4c7a13bc541263e1dcc3fd857f0d6614743f740c78072067c06384ab143a09dc28084a11ec20bf4182c7730f7a2e4a17ec579263e2fac9c08c0e84ef031c2558b9e818f09dc01c857913de238450f80c70a864e0450640c78072031c4f7419f85fa00e40cf93870f861ee492e4301883e392a17ec57909760bbc1fe41ed85de15e425d81ec85df32042558be0858f0b1c177841f10610bbe720842d1a710b1e7178e33084e34da14acee91d4a1bac7754287a222460415a4267933a127c4c7422b8ad64cca114c657222e17320b7c0a908bd05760f0872d253100e6115815d02de3c1401c81af835e150c4c7415d80723c140ae9351035f497440287c5033f2e4c4be415d845615e42d380391e0a4d4417c86d10ac60f1c78081af02ba0cac04982670df606f47a0819f06c208a4173426785f21b5c4c1422b8072084e9cd899e840715142a089a483df0f8410841e1895612845f8419980060c7a0cac203120105fe2b481ef0b0212ac5f84153832e135a088c295100902e60ca81108127032c0f04075875a4e2c2c0405385f6008201cc0391e0a0f1c2bc81d500a6470c3938bfb0ad615e42bf87f90ff62014786883f0f8a492c2848213096a2f8c2538e5680a7014c2bc92d280a70f1c0ea8f050af21c9c2bc80531cae142425a405389422fcc0cc8b8c80733c142bc80390956101201dc5410a862a3201cc07507ca3c140e2857909ce02e453d91c302c63a0c8d987271bc2032c0148053032a37bc09b817f0ede1da40a9802d007200ec6a28e0b1c7a024c7cb40b9878e07547828b930f861ee49d581ef151901d62ba822b04ce01d45d083c703aa15e439580b880eb0f1c0ea8f0523862fec03a4267a3c20f1c0ea8f0517261eec3e18f0d0f72465c9d581ef177108ae2b491e1078e07542bc87010a8a1c9c0cc80750cd239cc13386af170501d68ec81910aea0f9403a41998e020c0c358926280eb066479b91b30a52032c014807525de0be20c5c4a1151504fe36b83728223062c01440b9837e158c7b691a522660fec32c914c803b0f1c00e408d85fa21a2040c3a9027e0c042e685a5011901261158048806f2e4c53b402f982600bc01b8999010202e408882e514320ec459b83db0eea2a5c3dd85151e223c341bd81df03ba1c7c33580ef02e61b4436b8bc326520ba2088cf5514320ec41ed87bb0f7a2a5c7888f0d06f61dcc9839211249619ac438817301de1b4436b828717863d7c117811d02222e6c98f8c08817302e48a98312810302e42888999006e02e401783551e0a0b9459b8bdd25f2470c30c87bf17361d041bb82c723460202163c6b30df1048e78282c6805f304c4cc802f07ea2fb2017cbed133202e401b840b074a470c8d191bf1eda051c05684a3122e2a5c5cd8c090ae20c141d6837717261acc07980f11eb61eec3de87c10cda19bc78687ad0ec61d0c92592e90632048c1f586d305de00bc193440b9332128c05c803710e219ec72882e50b26459a1fad2451431020630c83a5153e2e8c2b881fb075a0ddc5c9866b1eda3c5463a87bb0f8202b407781731e1a1d8c92581230da21b5c0408bcb26522bd21d2c3d109c10d661d78518859315042a18bf4817302e460841e181b600a205cc9990172078451482c904ed078605c8037133212ac205938103c10ae61d883ad13e5) (q (ReplayFast.packedGroup 6 0x1fe206dc21306563cdc29386bf078607548d9816320fe15e406d8fa1116e1eec3518f0d253e0e5c19d872702fe447c6f084cf1c79036e79b85270d7e0f0c0ea91b302c615e494f83970e4e0f741bd803901b6032c15586e1027a0cec00081e31bde4d0c83283ed89d2392a1eec2df070238b41b88bc886570f741bd85670656159c0a68a1e87bb357c1ed87bd0ee64e6c59d91dd143d0dd636d92508613151c3ba42bf8f72316215dc5470eea2c42147d14113a909ee2a383b10b69081e0b191b324e6036c0658527027a078c98c81b683ff081c1e0833322c6051c351822482eb051c381414d8a8e1bfa08acadd181903568e38165057500260048b9c81833e843dd87bd1e22077c14781dc80e715449cb400989a6002416c80890e524ad2004c00900e6030416d810723b64a5a060c0d503ae030415f89dc8183030408a8fa125c21ef208ac17516ad03065a580c125f101ce00480d503ae0f743de883f0ee61eec044814d00e604520a6c3ad169628b40dc92091e5e480c7a78291061103063de883f0ee61eec1d68b4b16f628b413c81b91e5e0c247a7400980120b7459c8f45182d0026004827b075a0b641eb87bd01aa3c1441f83ad182e2a647a884be80130eb406a83db0f7a20fc8aa80c1029a0dd400481fe86eb4964610429b879a0d3a060c3ad01820352004c0d5029a07142308117075a0f6c3de81bb07161eec788857103ba077c5778b390f5a1e7c3238009053505361d683db0f763c3478887bd16e60e2c1ba8aa9145a4c8c983924b1e3a01742f8814c86eb2ce41c98a1a84f70eb406a837509aa158489b41ff9e8a2952004c27b001103061ba84d524b22bda004c1ff07da00cc00480c089ab273499e83da89a7022460c44d1871e427a0d0c38f02890046008800d034104565a68f6113b9003e0078114898f0b7433244c591ca0d6a15ac3b1055109562ef82b4811302249c080d4829747647418254820b04f4294852703ca078c1cb810504aa052c0a2446984a20de423444c1836e026493b42fb86e21b5c25a415b85f6056c8b844b5a5b230f21c2c67116d90dbe1b78b168113305c0448b3886930f1493f414f9fee46b42494089829e022454c83d123ae041c8ed80230aca4be43dd8f0d09890c9636881528113053c1c2868b153205d497c87bb0f46022497c87bb08de0c92044d1d916da03bc044432596ea0d245e741758d161afc2b282a916d9053e2b884b525f21ef43b987bb1e1a3c442608325056e06ec1c2868b022e077c0ee871f07161b4450d850302a6302c5e2854b02ea07240e5814f000912d6260838525f21ef43b98a1b0a0612d2260c3250946130497c87bb1e223c340ee81730e3e1b4426b8c110c662f12261c22f205913065ce9385182112fe2b884be864b0c945b644bf855227aa25acb9d263e302a256c381036d128e2b78c10892303dc5b643858796492406a40c18eaa0302192c571075e0aa2160c27925f24814987429d870a1dea023c3cb0ac646ac02342638f561242120c6d5228a466a10ec7ad04390886080809902b206da10ec7bd24c104ee0dd8f0d0f66492c369813a827f0df425140d597de04fc394821d01aa09046168aa90a9a0d1c3f682d9184e2f5460182212281090616c8665180630641d9854d064a211442487a10f8a45e416d82410fda4afa120c36714aa2904256802714f2128c4de80bf1b620a74096939e81ab305c10e813f05820b7460c83b30a9a19141929179107a3c349628263257d024e06a82550482063404942c1827e0b0210ec13f043a0b6416044b382c2074a10ec13f182e15c4160821d0ae244dc92d853f05ba12cc1d986451ec645e42618b5289672df457f8baf1e3e3c1c01342c18e5219946018e688577064c0db421d8576153c1d882a9043a2df215dca2f13d60ecc7b1413f8966305c15d82d9027d098e35f856523122db209fc2bb22c2045c09f836706ee4afc25f837914820b04561413f8576458425a84c104c604fc1d883d70f763c345e2880716d904fe4f58a030ce204fc4034263939a2af456783b104c6201a260c4c11532478450d8c11076213ca260ca41139a47841d892fb15f512d68b08117097d0b061e782c085770b8426084b50d160aec95f87ed25890aee1eb87bb1e1a2a641a387ed0576131679f871e89830b8415b8117096a130450d40bd837602f2261c375157912d68d191c3090f1cac24344b385b60b74395848909664a5425a40bd876230f43de838b017913067a68ab5116a1302235c3b108d512fe2b884bf07620aa44648abd09830de405e44bfa5ea06944f540bd8ae20ec42a78c3d26e631d449887bb017a04dc788800503bd12f61b48b30896b2d2c7a68a2c89672c1c7a689ea895b29041b78a80894f023c01444a385ea4c0224ac12b1dcd12460a8849082b305640b3802889231acc07244898ac63cdc8d18487a34a449c899448186721c2493d447f801605520f9c1f103e61eca23dc20d00510d461bc83d686230dc440388570f8a214c3d388510f621b5c1eb8387070a355c18883508473450c36a88510e8208e223ccf1f075a0ddc792413f90a61e9c42887b1027d10368cd840c88eb0e4414292aa80f701ec8a1446fa6724be2184c3090f6511ae98f837520d910369839211249604dc07c86d708190ad688f82b480a709fc1e6805288d3) (ReplayFast.packedGroup 6 0x55407e875d0ecd09f617a837d053508d61dd920a81f708d407d939b046a277c1d88a250d9108d611a8a25005a09262b483a0846b28941cc4233844e162a117c56b0afe1fec0dd83bf052e0e2c11941dba60e001490841cf8a8a151c4ef40fb805a293a06dc83f01b61a8c07d40f381e609f2084c3350006015207dcf2f0e0a26aa041c0830632358a041c083263639f2041c249185e39fa02ac2f5233a0564020c1c3071100b6020802d008b31a40118531020e02540e7813c805b010463481ad00820b6c01683c50082008c299852718d20f448eb8107022e06fc2bc81a70e560d240768d451c5a1c546f081090a26382c20d82cd1c7a111473b8134805b010416d80410af21c9c6a281071b92015471687ed07a2475c3708001004614cc2b48c69020a045c0ed81bf056e069c6f0802d01f61a8c0848e0b049200d411a89c9010615fc3a487fb0eba1dcc52180448213372408b82b7065e0c8486283a90b3604d46d582c508a2104c0508e6f058e1f6472540fb9c5a1bac739404187a203ec17a818f0b5e0df48ce8ff3045e475c35f91db0a5e04240ac81b7028a0934020902d067103ee1e891d701f511fe55885b9138508d611a8ab082071f0c3dc8d4881930a14081845d019202aa23bca2b2506281207dc0fb005d110e2bc84bb04ce395a07dc4e7088501166e48d4500aa36ac02280fa88b74a0c0bd8f110ff2352428b845a88cf186c97b44639e1627521dec94b077a251a205c1ff03b90ef61de8942880b025425344018ce22a6a119c3bf0ad6474c11982a087ab12841ea43fb81ea267a1fac5450a8e27021d0c519029a102a18fc5470a8226e20ecc58124da118a067c5450a822a8a05cc32b03b2012c05c80cf063e15ac0a68a18863f033c025832b03b202e418f920d14390c7e195856b029a0c7c2818a16863f150418f40cf80962a5c025832b03b202e41d080cf27362aaa1f8c04f1539033e4db854707622a741ed821b0f862a543dc8501019e160a1d0c04b0656076405c83a115350f961d883f08743140c1d0803b063d0e8615f8569029a119a067c4a5150d02e692d80b8818b15142a08c0e81730f942bc80b923861cb48d9907f015a199473480c518562d1c6338bfe818b0e9c5a483a1180102e62b591c31d06058c92a91b320fe2fec06780c502d202e4047857f036e20141b3937c87cb2a5c92d8e8302c646cc06780c502d202e404784ad05c10d6663b895686a70ebc31d432b80922d3a169c3fb05a50c0617a83c302c646cc0c984c083d707ac6a44049a7360122119c1ff0ee61fec45f41ff80ba0d4c0e441d986f60b9205ac03308fd01260258049016a2dc42b591c3046607642bf87f91e1a18a40ff423384660afe2bc82128467470c2b581ff046615ac8e181ff06c6053419582bf13cd08ce18087bb0f863c443dc928324ae27820ffc14d13d1052e0f59256816b29ac532814b238626b492b88050f8a094451a82dd0169052e534894d07ca312461f836706e20de44028a5b146a1f1417a836314c607fc05ad2f9148d0126025835900922dfc2b580b502962d9c93688050f8a0fd412882dd157d052e2b5907f029a27b205acb7f007225dc05a83f48093012411991c30ad6140c5af857f100a1f143fd87730ff23c44273814b23a61614128805d13ca3bfc9a985b9026e00cc050818305ba1dbc44c831a829715ac5af857f100a1f140a6832a809315e439583c50abe084c38b87150caa04748e1856b02961fe440287c525f209441808aad06fa01220a5c80f02950c0618085b906550d662738a6914d60d6452f849f0b0620143e28251146a4be452382dd06f50d662818a630a8215e4109856906b2291a1fad2f916110f964a684ab14d10f768ab914287330ebc364433b875e1504364432ba5f22742180d2f9160508ce01c82e4841716b498e41918daa150417c41679872287206dc83f0ee60efc9018f4f0e0e02b40a3863d1729034636d849f24a1012e0688b4f01a2036c0b3820b03222e34025854313ee08cc4f9420b82ce036c068820a82cf03440b342338daa1002106c37107b9082e0eb89ee8097024c588804b173d064607389ee812708cc89b83e502ae14ac0494167876215a406fc2a9173d012e2b4804a81a3036c06880df020a27920a5c57906562b7495289e681bf151c110830081a3034406d40d387ea2832068c1910af21cac110810501a21b8433d80d30cf61b8493588711df5034e36a8efb0ce22872068c1bf029615d48eb809502ce0e5c1c683990a06142410582e1041a0cec06980d1018e363a069c20d012a034c10980df1b1e196c24284771f6106461d885790e5608842b4939b05520644370823f897e00020c8c3b10ad20aa40a58191012a03441068c1b0a06142411f8d8e846b0dc42024221879e0bd48ed837d031e08d40cd8220899f1b8400086d70daa2f0a0c8c14b23ae06440b38397071a13041b38c46880319c424f8400897f1b541f444b98a82146215fc2bf0f85012e24f804a88cf15a450e81e30551041679b91b3019e031408243fd88ce495a195d39b13d9036e06d897d01b60cac2bc83fd13de0f2c172803906f607542d391df205a01a21fec3b105760f6c1bd87c30f72495a1eec6d910650cae06d939b1741036e17280db0af2084c25c83fc8427157c32e834883c70ebc4eb417fa66e)))) (q (q (ReplayFast.packedGroup 6 0x5fc2bd40fb8206078407d41678176021c0a8802d010103ee2b480fa82a302ec043805705c90396072884e81a715a42a080d2824b15a437a405796c6015c0c382e30279015e1e8824d03ca055c02b852f0341034e069857a81030f440df86fb237e158c09283cb25560a1404040e78d6639ca072c7eb126d021e05d80870096039c0eb815101ca2fec9c2892f183d05462a080bb010e012c073856901ca1bd44978c1481cb02ec0eb80db805a15e424340d3a0de24da05fc279075a0da410e926101ca1ef4351879f053d021e0118c69020e149c298818d030e05a404384b3005102ee06980bf01760c2459a40bb817e02ec4cb40d3942e02fe05f85410176034c01682bb0205034e0a88377126102fe0698347143200b49c289ee8177036c8f080bf017630240a9d3850095036e06d80bf0176012c62383691781043e8a08f070495036e05d8a16817f02ec1a3804518d2041c3f6818d030e036c016810f173202fc5e58bf5097a2cf205fc54724ae1fe43fd8f0d0ee645049a98b21017e2ee2087c54702be04d424b81cc81b727fc0618a20817702ec025827701b6478450c8c59100a31744eb40db8176036c02540d381a6012a086c6b72511034e1d685690a82197a05dc0bb0ad20ec425c40bb98d2061c0c683470fda041c022854101a615a4016815f026a0b6c24b80bb0b0103de3fc8f0d01ed036e4fe89d7119e0ed44fe836907ad034e50c8569141e034c2bd87f91e1a036a081c02d12f903ee3f8899e81f31acc1b6824081ef059c4f240bb8ff2201478687c501760ebc1eb836b01b745044fe40bb851e276a05ac01126ee3e2407540b1875e0d4201ad141130500b601a9255060600b402580bb016a0fd405840bb806a495407d8547006a4c1431e80b5060600b4025850f136626fc25286190b064e5434740b5806a495405a85470a8a02ec50f40b5806a4954181802d0172159c2bf88050f8a1fec3b98049054205dc3fc91d301f203dc05d8035099a4be418189d7076207fc0e481cb117a02d205dc0bb060600d492a93050c7a0d8c36183c5005a01240dd816b0172151c06d827925f20ebc16087bb0f6607f417540db88b6275205dc303005a02e42b3857f054220140bd87c525f200d492a836301b6275201ac303005a012c05c8567020600d40678866806b040c0868035060600b408180bb0172159c2bf82a10ff620140bd883f0f8a043c0a992f903b5043e97c89df249a276201ac103060600b405c8567009200d409d8353040500d6181802d009202e401a837d05ea040c05d85670afe4dbc40283bd0f8a459497c86a311aa25aa086d2eb1449040e05d91c305fa03ee181802d0172159c2bf88050f8a4be405d91c313ad03b607a9168806b159c01a854101da116c1a9898481db116c59040358ace15fc631803481b70c0c01680b90a8e0a840bd8b1e8177151c058c303005a10fc05c4035a6de0a840bd8962805b00d405d802d24aa02c44d583af01b64e6c4e040dba4aa0d8c21e89b0816302ec0c180fb0a060b6c1be80b101da151c92a8035005a040c2e5810d01b61fec6a48a96821b2a4451e83790725040e5538103148903ee07683b1006a00b421e8232816303b401a802d016103b6016803501760d8c28180ed0a8e0432076ca53262e159c19340b1a736296201ac0bb24aa08d412c80ed06c6357c07d80b125f21eec788858502e6135c28786d1039e151401a8a0b14620de408741cf817603b492a823504b20d8c1cc80fa816302ec1819255046a0964076836301f6133415b80b081f7073c07d89db1386040e081825081f7073c2b58303099a15fc0e78d5f0ff21fec4028f110ee61f142c2828326220de455c40ed84b20c0c05d9255099a0adc076827d25f21eec3de8f11107e02c423b80fb0a8a4e5c9418a2884fb02ec92a8259046a09f2141c56b03fe0a0a14dc4a5141109f62b5827d0afe151c4ea845b13b509f640287c504a211fa12cc503017507fe78881bb03be07cc0ff423585b6060a0b6c3c3070205b400190ba830703b42bc8723017603f6287844281f728141988bc681db02ec9c880ec817702ec0c1815302c6235c07d80fd005a15e439686651cd208d416d8dbe846b058c46b87bd0f8620fc3dc82350a12160c177849f07c108d60678d49246508ce9cd8a82830700b405d80fd01f60ba41e181630702060c1198c63019e4972119ca5914a24c5c9a0416d87020f0c17a873d008246740b6802883e32d1c1d38b4883b72c9c9268b2083070bd434c835c82a70df418040fd8176054c2b580fb027615fc07e827d0ff1054e9758398827715142a08b4281fb0d541f540fba38602ee01680bb01fa295c2b4802d017603f4528831f01f60f1437d8add1e161fe43fe8a4b1e1a1d041be805518e21a8c09d862914a504ee1e6823302a6119c51940fd81fa02ec4ec854105f210fc23186d102a6276a07ec0bb01f60f141d8856b0a8e15fc40287c507b20d9c3fd87731dfe4d4c01991d301421fe47888585026e051c0b9805d05960adc18182590276139c07e81da8277060c3b7831b03e204ea0edc8af03b504361dd8c40817700b405d831f049103f617a83cd18e2135c261835a817708d419d92f90f763c3431491972496288419289fe81630b2c2a3856b25f204343dd87bd1e221dcc2c281df26f2017409b80bb0162) (q (ReplayFast.packedGroup 6 0x99a08ac0ed01ed04469b780f781ee25c2086c139000d03de07980c3133a15ac8c488550f72316421f9387000e04e44cb40c3835e030c16980f7021a0a345b0410d81ee0c5401740f5875a16d2061c0f701ea030c45c91510daa2ffa06fc0df12b501061e0837d0082015417a90bb233a11ea06fc9a901be2522049c23d0125040e03980c081fb27044ae827b155503ee782800681f3150460640f78072001a079c37b000d039e96b84ab0401037e2a2822e8173029c0a140a18daa49aa049c3fb12ed01c6367913503a501768e091610911013e32e90d4800b001c16c804f00ba0014195809301020ec42b580de800b017402783b70ad6045c5c9837700e21eec3de8c750ee60012049c14b009d0176027800701260cac02e80a10171017602e83e514f502861fe804e81270ddc623804e80e315ac03840338daa0d0a002cf0d1e22151c0dc83b704a64dfc0f980a100660524206800480e30ddc996404f80e2001c89b853f1e0a3e2c8b0925b009e024c5cf8c1b021a3032049c093075a115c5f9810d17d5024e2b58ba108722e32027c071000e44dc29f916124b6024c0278a7b125e2aaa027c007226e14fc782916124b6024c02783f101e5013e53e804f14e101c650e80f900e2039c2b480f724d901c60388a0c81f306a450f40f3925e2a4a073c2d9000d01561be805481cb496c10340dba242095206ac16302d9034e3f68220817f15ac25140538382014a045c32b16a5020618180b880930c0c0244075888a11f2038d383000d017616c804a804b127c01240518ad601c201bcf51171100d678881bb242203cc3d940258ad60f72011c40114c1002e00881b6800f009400580230ad6001c2a18035022200da01ac007006900960038025165500de2c084a112cd002e0118007004a002c01680d3006e150c2b58471172600b47fe856b16360a5c5898165209e140c58a845b16160d3405f836702d2023c06a4037961e238459940238102001e011805d0a860094003802d006e15ac03a4037886e25f2011c02d0046017400384530a8610ec4a7400780ba01440038c670a860ebc22b8c1a800f014408b805d006e139c011802d14e62a747d6884710921ee43e28027049603942818669147e026454a86af01b637ac6a0808b0ee2001a072c19714fd036e24c858280a3017402885430731014600591bf1eda00dc056814723460174011802d0a12014453a8a8906ee1264072858280a3150c1d780db00a229ba072c8050f8a498206dc54309320fbc06d87fb0af6147c28e823681b71ed43f5852280bb00dc281802d004600940698a8b0ad60ebc5fd805d172e0a5c5c740d3801600948d180da8193150c6a440378ad20ebc012800b005a00dc8d180d301924e6c8d1865f1755034e012800b234600b421f85450a864e145cb40c98a8a0b4201bc023075e0094016803701920b2436440c9805a00940648023073200da064c5410a864e145c740378ad200ec2bf88050f8a10fc01b40878c9e30aa03dc37f086500960118087004a01ec0648a4f005a140c01780e501a60f6a072c3ad05262c62064c087004a259a03dc02500f6008c527856b15ba2cd203dc8050f8a00940168b93162100969cd8025010e01ec281802501924be42b587c30f7230fc08a407b80f600ba069d1910f750326043800b0192468c4cf40c9804a0ebc043802d019223444cb40c9900a1f1484883d8818b179462c40258046021c1ac85770049021e005924907220eac46b815716c6470406b925901a615ac043813b019203bc78a4087a4920e441d588d702ae2d8c8e080d724b215ac06280c901de021a064c0c9092e3eaa069c023001649648e080cf153a00b454a810d14e5032684284a70269030e2a183d4817f06240ad40258046009205dca7b18720caa043cf1303bd01d60f0807480bb15ac32f40298a8e150c4da4025805a29ca005c025010e002c0148547143900a6005854713ae002c2a38c630b06143c14d400b899a15ac2bf88050f8a1fec3b982a123a64be4014805d005a103c4558eff26a600cc09b81550142002a043c023010e151c4db408780460922040c023149d00d60168b10804b0094040856b029a009401a808180460c7c22540518ad2197a01ac2fd00530eb43644025804600942a383b10d920922012c02d13e2274c19d89ae8047008c01a85790e5603f2011c023006a095c281808107ee014401682b9010e476c0cd818f0ad204040ad8029012a047c1b38024810f00b45dd8b85164628041bb8b30810301441fe803504ae054c3f689fc80a3030c01a850304ae00b415c843c804700b401a80230cf6012c2bc872b270a140c16740238ab2008c6348045019214c40c68187027a069c0af83ff00a20b6c0a740358102012c01a80870176303c0fa91b7178220f48f08f0d233600ba05dc0bb0102012c01a8087237e3db40a380ad02a600bc8f08b3516d202fc5e04081806a021c05d802d00ae15a40408bfb1732034c0728bb309422faa072c087006a02ec0168081181d034e0438035132d020602b8080806b03ec02580350af21c9c016866901cd00d601a80bb010e05440f491d9005e476c8df814701f6012c06984a101f22eda01ac0bb010e05440f491d9005e476c8df814701f6012c2a080e5006903ee0a88087068e00bc0b380fb024a15a42a0802d048a) (ReplayFast.packedGroup 6 0x2ec45d480610a1a2e92051c2d916f1022e9c28c1280a7022c02980a2814f029c5c240a3800a022405180af017629dc15c85710552030e16c8b508177001404480a3015e0b644f78b4f076215b415440af93ee2ea453d86d5096a0de416e8ac48147454c16c851101462e145d480a786222d42051c6d5233621443a08b9f17122e04049c3710619014e02983ad06ee4e1454b857105b2024a029c0050112454c16c80a3270a02441d68bd114522ddc60e805304c5028e002850d011102465e1831116d5023604c8d8681172c449c28b3680f701ec53a86af14f901ee358831280af0014577404b800a2f7a024c04915f21ac456040498d5e1acc5634003800600bc2838025800a1ddc0164007800a2a62001c005004a47141e18007000607540258049015e030a024c005004a01248e28c188097035409f4003809200948e283c3000e09fc085800300960014136404b8606028c05d4049a386009603d804b270a01247828511004a2c445d092f90f821d0c5cf88f31711012e024807b1e0a001c02b938523463db4023808b14920ebc97d837106f229b40258a36811701ec782804700923db48d1938509ce1b548a1800110ae1b843e2804b25f20944557407ba70a01ec048808b270a468c06e808c812301ec9c28007078e09fc7c580db011b12dc5cc8b8d173e13ec5c4408b8cca224c3928e6880f71444024406985da0db418b87c68097001c273873d06fe012c0668091233a08b4046807a8097001c39e83cb0df60f342ab84e7037a11d4955848906ae029c26585890a7901269c280c4800f4e1400391c5169e001c8e293850096454c024808b02ca01a2045c3b300c24bec1b88b8280930b949c28007238a2e840038119009615cc78180cb19b20e7400c8f8b1e0a139c2ab91c5037a08a4024404b8096001c8e2938501da29ca025c007238a00969c2897c800f00149c28007011603444b9400789ce4e1400380250dc2009c06487010e4e033c83f925501860ecc06f804b05be0e0416140df81ca01441b38b168187001406189a0819f00145c3927d07662c5a064c005270a033c062c0051739009600286bf0a4e3cdc5ce4007a70a001c0518024800f00149c280c9000e0f0c0b18c71018a1a8c2a493210531032600280cf000a25fc0768a78804b00140648005004a033e06780d1800a02ba067d1c3134d0096002897f170e29e493e86d9053a0092064c007018b02bc05dc00524aa2682003c005076625fc0038a78814702ec05140c3800a08344c340bb800a02bc4ac88c1130d028e0028b87118229e2040cb410c8e191459640698aae15cc79883f31e01014e1b6818480a300145e2404b800a2ef44058b248093117c29e84cb0d36499201dc005183100e60028776805b00144cd40298ada1bd2013c0051e7d009690392d6800f15bc31d4005807600b4024800504fe00e400383d1004e0f04943818f06fa16bc6618db2800f4e6c012803b005a001c2bc80050096159c0288029042603f2014c0290a8e012c2b3805304f6062c1ba8bc680a70014014804b12a22554068895a80a348340124029809200ec016827f078215e40288729196a32dc20c40258076012c002802d0092001c2bc802513822504028821300520202012c03b005a01240038579009618cc01282130e524b445024025800e012c319805313f62f1c2a1802480a700ec0258567005a001c02483cd05ea0df4028834f1462097c50a40518df6014c020403b988a001c05d89ee804f1b84034804a800f009c07d8049000e042c025803b269210fa001c1bd000500ee05d8049000e042c2bc80510a8600ec9528a7080a310fc025400382c60df485d80030831009e07d8051018615142a1804b004e0a4c60340278186001c02482d70146150c08b91c303c24e4c0138b8c818707ac0254051800a030c02580c5021a0142062c203087d030e00280bb009215e4003804b01c211943fc80c3254a03244bd40c3a6a24972025c007000a0dea024c049009602ee0028007270a0dea024c0050091024e4388f5a810326d44d884a106e9014673d843e8093014454d8093009202042558051005e008c05d85830ffe1d0c157850114b902ee06180808127020402884ab0b061fe478680230fbd012604084ab00a201241bd809314c6291c2a081d0809302040288049019e30cc1958a6b018a298a024c0510102012405d8006818712ac9c48c38817712ac7aa86a301260cac5318365044a05d44d640939866150454a40498126012407940938ad2020402880bb1866024c9a440bb8656297c2a180f48127156c2bc8c33033e00a431e83cb24fd01262b4808100a200ec0ec87f91e1a024c619804881274e1405d408180a215a44ad894d231221543dc83590b0501460288049010203b40498051010200b418180c30322268c118860d01bd030e04083151325024e02880490102039c0248081005a15ac0498633038e462442a87b9018618349c3843e818700b40618e7b1a91030e1b182311301024e04080490ad6071c8c488550f7231644c8809303522692049c2bf0059014607c8b6f01f203dc088837b018601442a28b7080a312ac115809300a22c12061c0f9022a151c4f280f70956030c2bc8408822b03dc2b580f901ea0caa088c29301ed03e608a80f725ce22e408880f91e221fe42c18c130a02))) (q (q (ReplayFast.packedGroup 6 0x3dfc2c9800f0c320112007c3c901b2013c0078134808b031c316804480b70084032805b05b20014288805700260f4c28386e1004e1bec16e862d000e014c32e865705620ab40348709023a19ec30c806f1a161c3a037c31d064606dc5d693bf0c2101a61e485550a0e1c542fb85930b120bdc0b78134801f003c00f402180b60b64002851100ae004c1e98507004e0f242aa86fb05ba18b48b5805300de0024034807706520c7416a8c89054a46d40108135054e47ea03bc3c90aaa0b7416c871503f2164c15882ad026a46d416a406995ca3fec5d682ad26c9016e16c82dd000a45ac283851100ae004c01383c900d201bc2aa862d000e014c004837d05ea3fec02d82ab055a3dfc2c9804f015501be56d8a3b138e2aec2b782b480d3015c30c80050a22009c1e4806506fa0bd403486bd000e016c16e862d00a601141e4855505ba0b642c98f7f01d2065430590eb08260d82034c3c9239607e2032c0050a0e45ac004405ba2224c2c00f4057800a141c00380291825009e3928026808b34f4726842b1c65009e02d82d900a6001c002851100ae0b74316850722d6045c00480c7004e43ac022405b85b2014c00380050a22015c3c682dd0c5a141c8b58009018e01fc0ca858d0b0e484c7c785ad0b56005c00c845f099632d429e4057896203646368135001e0242022c62d1cc2091c56c92ad15c100c64718031085610746b840319ad210947584027832a39847258e3d1a8a016c018806f0109001616e82d90112009c284872d00ca18b400291a8804f02ec044805305ba0b643968057000a19ec6c4802706fa0bd4755824f04863bcc1078e94804f1b840138efa800f0b7416c828b0a06143c28680650c5a022405d872d24b6001c02280c301b60ecc27940079a121434044850f0a06045c009800701e6028c07a80c906f2022a003c50d0a06001c057803b014e02fc081405380d21434034850702360024034808d0aaa014c04085070136046c04a81b5036201da00fd18108063ca400f407785ba18b41e4812d02660b641518481050e1a7418393630d4602ac03b8bf1017201e44258a3c817315c411c8a11056a2d82055c07717b22b545038a850daa0de425a408d80d204a4096813302361c9428381b5036206ac2868093050200241e0808c812714ac84e40918aa62b4c79a85312305023604a808f080a03fc07e408180d204cc28681ab036204a40968555079216547bf87150a5e14c432c82a7015610140a2934b05fe1b2a034c09b05ba18b4044809b05ba1cb40328e60805300a450e83b11e12466a030d1c10e4900a66068029011201840764029a38a00a45cf40519836287406091c50a1a45ac1d98b9f06ee01441dc80811e7501465cf86b10962492492c88d7071e0e343348147036214440d981a7108601a46b08be51d422f1c212835f1ffe3a6a022c08901d900ae2aa8c4e8027004c044802b01a6014433d804518d206340d6872905b6209c81f81ef00ad014600980890e520144083808c80a3004c015810501a6476405380890e52023416d83b100a203741b78056811b03ec7374053811e02540d581b1025a04a4089402b8176004e28391530126014c3708013227a19ec0158f8f0ce2024444188530e861a3436a8ed71de2109404640938172012c04980528173012c1e78faf01de47840298bdd0ada3c841c382a881270c445da402ba2a6014c30c861b00560c44564402b85ba026430c913d072a004c8a9867b0ae606fc015908b1f5e079c8ec8187072e0e7437080b90e4a155412e85930a1a04d40d681a702be024c00440b99df61bb40d68eaa805744f433d8619072a02e42aa81010132004c8a98573022e1154093812b0b2a141c3708f8f00561a1c0048159070206dc09e8f330e12399c3768ea880573b2c7728d791b5e1bb40158e9f074606b46fc40b98e4a31b43328ef90d0e1252049d29b01720cda029d153227a2d5489e80530a0e2daa029d13d22a61b6c02988510e8214440498b5a811b023431640cf819e022406a410985ea04248c3411580aa42ea088d2f30fbd04361b98a4d0c8e2a4a085c435152103e607c802c81a3034401640fd89924d2a021c44f0086101a002c005267503ee0028384811300140444065800a019207cc005030103de0028c0281eb001453340f3800a2df2076c0051859039e0028c0481cb001451740e1800a2fda06fc005184503760028c1081b7001461340d5800a25a2067c005169903360028b388197001459f40c9800a2af2062c0051445030e0028afc8183001460b40af800a247a053c0051435028e00289ea8117001405f83b3187a1eec0f980c116ea00142b783b318ea30f40bc87bb0f7a09bc78884912521014e441914116a90026002800900a602245d38a271ec230a2029c009173628641bb8c3d0f7a1dcc98f850d181100262378053011600240029385014e30a45a480a322a644f45e9831116f1028e55384790145029e9c28f6114310026002800900a6022c05789f31756030c53b9153227a029a061c8d9162a045c2b880c1018502be39280c517420ec48cd884f03720e2c42a877f107e1dcc2b686d500c2085c90480af0c7a0324636850d171d03265388a490962068c56940c593f2018428689f08117022c05dc005001102be1df85510175022e029808b015d02ee2059150815f) (ReplayFast.packedGroup 6 0x2bc725407d9b0a3b540578ec080d7006c05880210a1a0b6c8e2806b0262164c7988f6d034e19a4370807d04c219fa03ec67b000a1994095801301c23a4c6e98ef9212a37ea035c01b0162008404c80130a1a002c00e808b238a155c03e91bf1e021c9431783ab052a0254035804501b501f600d80050042026400980b10a1a002c00e914b04c2069c0ab80e501ce049c03e81f681cf006c2ab80210e4a16542b282db0cf6026469583ab01ce36146d88ef91daa43a477140e7800a099406f40e584ba115403e40e18cf604c4009800500d2224c7fe81bb01be0da4087824b05da21c40f887bb0f660a446d640df978e0cb45df86471639012613a85a10431008605880210091036e5f683e7176d021601980ac8043006c099809b0c5a023c002850d11da0084056882f082e08442d09130809302c400d80130a221434005862d0092017a03fc5ad0b4213d403f404980361444316878d0a1a02c4002882f0092161c2c9858d1f1e104400685ad0b4216ac27a821500fe021469a80651941012600d8511016219dc00d80b10a22143406d882f0c5a006c0028f8f0682104400b81350b4203ac10a91c502fa34d410580491ce5036e058801b0a221e3428680050b12163c06d40dd8cee036e7c783410822005c09a85ad0b5603ac0de80848017100c7ce800a81b338049bd803d1acd025604a8eb3016e35aa04ac0bf012902c6283801a8027006c28380b10dc2004c11f40b1a2a6006a051c0a301620de441b40d5817234ea069c04b1cc1033e1d881e28197022469d40ad815a032c71980ab1c81032e05e80b31c5d03161be82f5036e130404c838d098902ee00d802c815b38fc71880ad1c99027e75d8ecf015e35f2044ce4d000e38c202fc05f011102566b980ab1af5022e3718f66811334dc69e80ad1a7101ce0cc817080bf017c71980af1c81017e05c80071c5d015600684068027006c288801280a74ddc09a404f8daa144402581110c7a009c35186f080770f1437d855309620bd41be805f00aa02542cd90c5091a123c38480928037006c0278089007603042a49396803702ec04480050182006c029809f00e5014e044803b0182001405d925500a6045c067808b13ad006e06080bb0112001408b80f70036495406280cf256615f2062c089018a03947a680e6818b4acc9cb401b8112037c00d80e080e7037c0658073018903462838008806f00dc00040cd96620f8a064c36725f5001e2168006818f127400340c38952001a05fc42b000d02f621480068173109c00340b7884a001a059c423000d02be2108006815b107c00340ab883a001a053c42f000d028e30f8006812b0df408a405f86fa042202dc05f00b5010e1399228806b1764021402b805600d2013c02726c502362a68446811701cc066408185c20014173407f9efe02dc3884069821a042a025c619000d011624d8006808300a41f4403581120342013c0690aaa034200fc00703da38f200ec459004e001a00ad21f251d001e5f0801d002a007c00380a314120ec41ed87bd0ee61eec786808d1eaa1a8c2344007800e0ecc5f14007803a0f6c3dd8f0d17c6007c053804b000e00bc8a091531769001e02584ff000e2f6a00fc0a71316007c50480151e0a029c7ab801c803f00740dc83b107b61eec3de8f111e1a07cc3b98a870ae222e405781df03ba3c74078866d003e2f6c92f854b08d62ca49a981c9171202cc09b8041069600d200fc0a7012a012a00ac0150102007a00ac015003a029c4c4895306f2011403f4015814e262c00e80a70096005400fc08b1411005611d82e7002a0ba200ecad7003a020450489f50f761ef47868773003e0236053804b13162ca492f91d117b61454046871e806f1b54017401f9412007c4fa87bd107e1dcc5f192031e9e482479780ad028e18f435192a3006d007e50489f50f763c343de87730156029c1e4865d233600bc00f800d04120b5c41a8a8716b606744038bb4803f012c92385930cba0f2450484ff17b6007c2a59355091d02ae1d880af0ae227d43dd8f111e1a077c0ee924b1e3a03bc0b986d10cd64ca405540af8ae20aa45ad40a3814e048c0254081814e000a00ec01d17ae006c5f1401d814e020400e8a090116262a00ec04b176a00741d2831116b5007600e8a8681030074053804b0006454c5048953248a2a1200ec0a70ae202bc5da80a3010222e4154847912f20ec41d782f5141200744b2408192da02045ac40a385ae028a057c0a705f601fa051c571079a09ac11380af01461eec7888f0d26620774925839f08d902be053836706ee087c58640ab85f62ed2053c0a7000a2ca2053d2f90f763c348cd804b0a0e2f72051c3d917260ebc586408d8daa023204acf0d2286023627f802e80832ed43c683cd25760102045c3b1038a0f6c3de8773141237c45eb40859f1e005c00c81208103045c922807f8006282203cc0890e4d01ae0358b9e80ef00ec044802c80df16949dc406b8d621acc61240698aaa0222032c06500d24e7457440698c8e1914559406597e22adc3278b0080b717d483540579b0a1a046c4405380e6029a027c005019901160d280bc8067110484340318e4a2b4a013c03111c6141448140218dc200cc000400f97ea1b6c5dc40078a9201aa002c0050a22015c00980270792155416e800700a60b64010806500b6)) (q (ReplayFast.packedGroup 6 0x8200ec05b1af23a7c29b8fff1dc9006e3c88f95040a006c7508e811d3e372c6f98631057a018c7ff8ea280370c3c72940178bb6002c13885d90bae188c11d80170f223e54139801c802f09c400585d90c4608ec13980170046006a00bc0171aa9008e0138d6f1d96016429b85f50446027c86f833f004637da013c0670fd240a41a2833f013e1b8c27c8d2d015e37d2011c4f90dc500863758e8e803b380406c80492206006e74b8e99015e357200ac48304c2188c00284bb0b2616841388623000a12ec25b85530bb617642ea85d70476005419e8021003a006c6b68d751ac6353c6ac803d22061e0c3c787e9225a008c697401584e2188c00284bb0bb617642eb823b004e005400ec01d1b15005600a801b81160bc200acd6d1aea358c6a78d271ab200f488180150035009e2d08623000a484c25d4023856e4a72010c0a9014a124a00ecec5015e3b6a00dcd631b12362c6b68d4f00b600f448340158f061e3c00a401180223ada00bce87015e3a2200ad12d056e3fc2008cec9015e35da007cd3b015e38fa005c6230016003c5f880c7000a2672007c00b0b4200442ec800f0c4609cc009cd37016e38ba007c623015602fc2ea85d9092e002c23085db0bae16842df8011001e09cc6a54011a4260302007c03d047609c41398d5b00920c3c8818b9f0f16009c3e88c1b0d5e0fe2005c0050c460114061898f0c46030c016800b0e02125c2ec85d5060a154c185400b8c46030c03b8623008a030c3c684970bb217542eb85a1000a002c182815d214e123c29d845d133e3d54013825b01c64da400a897d007e3e344cb86b30091002e2ea85d7132a009c4bd93850a0e00ba004c0cb001234dc05e8d3c8013029c71980bf01110016002801b0a1a00a4002801b0a0e304a002c00f0012002c00d85070026001454b80d1019e466c97d885106f21d0451f804f05b6008a007c00b00262a74009801b0016143454a8009136e152c10d400980361444286800923821c94007400b8012002c0308005019e006c068800b0a0e0f6c3dd8f0d00220b6c8cd8f1f16d50046004801b0b1200c42838005010200ec267400b8036144400582db0c5a034a007c4b116c6035c048400b8102026400d8009096219ec2888507001621c40258ee71b123bcc05b938f1db1002e00d867b0a22141c002804b0daa466c42b87c5001619c497c8b0480173bcc77d806f1ecd002601580110016006c00285110a0e002409981310b261634040862d008e003c0388f6d1a563cc4332838f0366008403e808300c9003e01580508013006c015800b001e141c00b8008801f002c008802b0082006c2868511001e18b400e82f300a3034400d4049812a3b346bd80af1d71011e00d85070a1a14441798008801f006c00785570a22141c417804703663c048a784d0808f006c2888507105e453c1b0400f803614442838041001d010e02180ac8083006c283850d0a2223b4316808480570044005801b000a0bd41be802b0266026c047850d0a0e06ac0d888ed018a008431680ac8057002c1be801b00221444286850724d20bd4316808100be00861e6882f233e3fca008c00b0036001404c837f0a0e00448e282f50a22143493480210056007413082692296036c39283c5004e0ccc84981a706c100ae00d859300420dfc286851124d2026406d40218036144404c850706fe20bc00784131ffe0d82007c005001d005e0d381931e610046005837f0132006c00285110a1a141c06882f30022005c2c98725003a011c4178274802f004400d80d10a1a1444179850701320b6c002805d098e00ac00b8d85000e3b0200bc00505b6006c28685070022034402e84c7005619ec0e2851105e6026400980691126005c0108057000e3b0a015c67b1de63bbc01088928023006c00580d1038a143428882f30a0e0dfc04c82db00260014309826122960044392867b271e01f40348893002e008476c81fb01563b0a010d38510e1004601085ff23be0042010c6251e5601bc008c1f9071e407a005c00b0022006c283851106ce001400483810dc20084020802b07bd01064eb89cb0142028a015c0cd0001008600280cf0191004600581b3036a006c28685110026471479891bf070604c43348271098e0044010807b1dc23bb40538d828043004400d85110a0e002c0d991bf238a0e0c13884c70aae3c041d581c506ce001472c83d70f7a20fc0258bf100a2023461540118036141c00581b3237e47142ab8f01075607141b38013000a037c0348893002e0f5c3dd87af0021005e5f88051010e2d1a008c7c703e20e9c3248c00801f3e3c1a080528017006c28880b10042026400d8013000a002c417800f238a00449c78049082100460088161036d003e00d8099001e00ac00480050cca143441782db00264e3c7c78d292102453c20882751e2e005c00c81b7000216ac1e9828900e601046508d0b0d023462015c01b013214343c680050b2616242c780dc801f006c04c850d0f1a00142aa800f0b26162406e400f80fe1042005c0b10042026400d8013000a1434005806b01c21554007807f001200ac795805e801f026416d801b0b260014009800f028e06dc05a90250269003e00d850d000a033c37083db00021ef405087730392236c2a5800e81c3004c00d80b100420264286800b0e4a036e6a28e3d0117) (ReplayFast.packedGroup 5 0x50012008c0018007000210c400540098002001c00180230012002e9df80128003005401786d50046005c0004009804612dc01180090032000c007400980360054002802f0032001c0018023004a18b40088017001616b430180090daa011a004c02700424d3c004800d23f1006e00c80030046014400b8005006d00660038023277d0026159803c800f008c00180090c5a09c400381b68013000c01180090862006401f80230095006600484310006008c007c00f1a8900260118003004a005400980290011000e0d58002801f398405c8e4a800f008c00a80070862003c02c88230025001e0118cb51a8a0064026802b01b6001c9c78e608033008c0078e5700b2208c02240038046005484380030862010c00a8023210e00140018431036a009401a8fc7201e01548438035005e00640378000803313a425740038046000c637800500360054016801d006600940da8027003e3f1c3718031089201b41cd8018803f005400b9087003d00c604b873d0d3e00c2019c015210e001402d402d8072000e00a80250046000c02480330085000e0128015000a00bc01980031f8e01bc02b40038066008c01d801d005a1234245802300060ac490c401b800a020400a809d003602740208483004a016c0378fc7003d010604e8033007600947e3806f00b9003e00780410011004e029804e801f004c0074037802a00da02ec01500b700bc02bc05700010166011801500964e3c004405380a602dc0538e40809f38fc06a8e4c80330064006840708061694239804e80af0fb46f740559bca37a40598de6807b11cc01e40539a7a02cc69c405180a601160228051016e3602029cedf1da202e46bf405181660112009c013015602fc69c404d98de0084013910d009a137c2398075007a16940a080150995013e265803c80970054012802980523e3c2d080548093113447640479d8e3b740578d8c808b3b4c0538d7480831804008403f9cc235140038e3c807b31bc29e403b84e602b201cc005096d00c600e81c31eb1006e9e0801a805b024c00d402b85e2006a014d2130035009e2c3801a804b143400d40238a22006a010c58d003500762a9801b807202ea00bc62d00163d9a00ac507002a01e401240158a0e001407c40118c5a1894005c2610015003e0078e308017176c00580151c0209c42ec85d50bae188c2d0823b002e3a7475b8ee11d1600f488187830f1e004420a833d1b9e3d9400e4011801600542ea80170bb2188c1398010802f3d942ed800b002a380413885d90bae188c2d085bf0476005c20a833d1f22036400d8021003a372c6e8812f1b6900867408e8d1ffe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25590 : (runProg 6 (evenMask 217) (s25590,get4 s25590 0) p25590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 63] [12] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h60 h63 h64 h76 h80 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,Z5132,Z904,Z904⟩,⟨Z1759,Z5805,Z1759,Z1759⟩,⟨(R u113 Z2604 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z160,Z4170,Z160,Z160⟩,⟨(R u93 Z1076 93),Z5253,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,Z6260,Z1963,Z1963⟩,⟨Z2841,Z7580,Z2841,Z2841⟩⟩,⟨⟨Z328,(R Z4576 u120 120),Z328,Z328⟩,⟨Z1304,(R Z5413 u120 120),Z1304,Z1304⟩,⟨(R u108 Z2270 108),Z6658,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3158⟩,⟨⟨(R Z535 u12 12),Z4840,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u76 Z1453 76),(R (R Z5590 u39 39) u103 103),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,Z5172,Z959,Z959⟩,⟨Z1822,(R Z5843 u120 120),Z1822,Z1822⟩,⟨Z2651,(R (R Z7435 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4282 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1121 u24 24),Z5293,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2045,(R (R Z6330 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2942,Z7709,Z2942,Z2942⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4630 u39 39) u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1342,Z5447,Z1342,Z1342⟩,⟨(R u45 Z2305 45),(R Z6712 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z564,Z4884,Z564,Z564⟩,⟨(R u93 Z1494 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,Z5203,Z993,Z993⟩,⟨(R u108 Z1853 108),Z5996,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2744,(R (R Z7455 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z269,Z4370,Z269,Z269⟩,⟨(R (R Z1172 u24 24) u31 31),Z5345,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u45 Z2089 45),Z6432,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2990,(R Z7762 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4751,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R Z5490 u120 120),Z1363,Z1363⟩,⟨(R u45 Z2330 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3333⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5071,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4020 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1022 88),(R (R Z5227 u39 39) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨(R Z2782 u120 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z293,(R Z4454 u120 120),Z293,Z293⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z5380,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨(R u108 Z2178 108),Z6548,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7809,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4791 u39 39) u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1410,Z5553,Z1410,Z1410⟩,⟨(R u109 Z2364 109),Z6836,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3388⟩,⟨⟨(R Z771 u80 80),Z5103,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R (R Z5149 u39 39) u103 103),Z921,Z921⟩,⟨Z1763,(R (R Z5817 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2614 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z165 u12 12),Z4184,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1091,Z5270,Z1091,Z1091⟩,⟨Z1969,(R (R Z6294 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R Z2862 u24 24) u64 64),Z7597,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z340,Z4600,Z340,Z340⟩,⟨Z1317,Z5429,Z1317,Z1317⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6669 u64 64),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3195⟩,⟨⟨(R u76 Z541 76),Z4859,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1477 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2467 108),(R Z6880 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z5179 u120 120),Z970,Z970⟩,⟨Z1830,Z5855,Z1830,Z1830⟩,⟨(R Z2677 u120 120),(R (R Z7441 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1132 88),(R Z5303 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2049,(R (R Z6338 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2952,Z7723,Z2952,Z2952⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4642 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1348,(R (R Z5465 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z6766,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u76 Z599 76),(R Z4899 u120 120),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1499 93),(R Z5639 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z5209,Z1003,Z1003⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨Z2750,(R (R Z7459 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z277,Z4401,Z277,Z277⟩,⟨(R u88 Z1180 88),Z5353,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2128 109),Z6496,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2995 u124 124),Z7771,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z465,(R Z4764 u120 120),Z465,Z465⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨(R u45 Z2335 45),Z6795,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3351⟩,⟨⟨(R Z694 u16 16),(R (R Z5080 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4036 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1028 88),(R Z5231 u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1943,Z6148,Z1943,Z1943⟩,⟨(R Z2786 u120 120),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z297,(R (R Z4482 u39 39) u103 103),Z297,Z297⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z5388,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R Z7816 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4808,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u32 Z1414 32),(R (R Z5559 u39 39) u103 103),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6842,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3413⟩,⟨⟨Z776,Z5109,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5784 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R Z7301 u16 16) u80 80),Z2575,Z2575⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z5159,Z930,Z930⟩,⟨(R Z1812 u103 103),(R (R Z5823 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,(R (R Z7415 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4222 u39 39) u103 103),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1105,(R Z5281 u120 120),Z1105,Z1105⟩,⟨Z1974,(R (R Z6310 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2893,(R Z7622 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z349 u103 103),(R Z4608 u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1323,(R (R Z5435 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6680,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3205⟩,⟨⟨(R u76 Z545 76),Z4869,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1486 93),Z5619,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2475,(R (R Z6902 u16 16) u80 80),Z2475,Z2475⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z5188 u120 120),Z983,Z983⟩,⟨Z1845,Z5960,Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z255,Z4334,Z255,Z255⟩,⟨(R u88 Z1137 88),Z5315,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2071,(R (R Z6344 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u60 Z2959 60),Z7735,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u88 Z395 88),Z4656,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1353,Z5476,Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z5061,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z5648 u120 120),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u113 Z2514 113),(R Z7030 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨(R Z1010 u24 24),Z5215,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u108 Z1861 108),(R (R Z6042 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2755,(R (R Z7464 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z285,(R (R Z4438 u39 39) u103 103),Z285,Z285⟩,⟨(R u88 Z1184 88),(R Z5359 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2158 u44 44),Z6516,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2999,(R Z7775 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4772,Z478,Z478⟩,⟨(R Z1383 u31 31),Z5515,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2339 45),Z6807,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3357⟩,⟨⟨(R Z718 u80 80),Z5088,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5694 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z7148,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1033 88),Z5238,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1950,Z6200,Z1950,Z1950⟩,⟨(R u63 Z2796 63),(R (R Z7486 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z302,Z4492,Z302,Z302⟩,⟨(R u29 Z1261 29),(R (R (R Z5393 u39 39) u103 103) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2220 108),Z6592,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7838,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z510,(R (R Z4818 u39 39) u103 103),Z510,Z510⟩,⟨(R u60 (R u32 Z1420 32) 60),(R (R Z5564 u39 39) u103 103),(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6850,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5120,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,(R (R (R Z5792 u39 39) u103 103) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2586 49),Z7323,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R Z5166 u39 39) u103 103),Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z5830 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2645 60),(R (R Z7420 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u76 Z184 76),Z4257,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1116 u24 24),(R (R Z5287 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2041,(R (R Z6318 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z7697,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z354,(R (R Z4626 u39 39) u103 103),Z354,Z354⟩,⟨Z1333,(R Z5439 u120 120),Z1333,Z1333⟩,⟨(R u45 Z2299 45),(R Z6698 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨Z551,(R (R Z4877 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1490 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z5196,Z988,Z988⟩,⟨(R u108 Z1849 108),(R (R Z5972 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2714 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z263,Z4352,Z263,Z263⟩,⟨Z1160,Z5325,Z1160,Z1160⟩,⟨(R (R Z2080 u103 103) u120 120),Z6408,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2971,Z7745,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,(R (R Z5483 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3323⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5066,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),Z5673,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,Z5220,Z1018,Z1018⟩,⟨Z1867,Z6068,Z1867,Z1867⟩,⟨Z2778,(R (R Z7474 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z289,Z4445,Z289,Z289⟩,⟨(R u88 Z1230 88),Z5375,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 Z2173 108),(R Z6529 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u60 Z3009 60),(R Z7793 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z488 76),Z4779,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1406,Z5542,Z1406,Z1406⟩,⟨(R u109 Z2360 109),(R Z6817 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩,⟨⟨Z722,Z5095,Z722,Z722⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z5755,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z5242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,(R (R Z6234 u16 16) u80 80),Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),Z7495,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z317,Z4508,Z317,Z317⟩,⟨(R u93 Z1287 93),Z5401,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2225 108),Z6620,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7845 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z530,Z4828,Z530,Z530⟩,⟨(R u60 (R u32 Z1431 32) 60),Z5575,(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,⟨Z2435,Z6859,Z2435,Z2435⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5125,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,(R Z5798 u120 120),Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z7373,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,Z5133,Z906,Z906⟩,⟨Z1760,(R Z5807 u120 120),Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z162 u12 12),Z4172,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1077 93),Z5256,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,Z6272,Z1966,Z1966⟩,⟨Z2843,Z7582,Z2843,Z2843⟩⟩,⟨⟨Z329,(R (R Z4592 u39 39) u103 103),Z329,Z329⟩,⟨Z1307,Z5419,Z1307,Z1307⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6660,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z536 u12 12),(R (R Z4841 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5591,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6875,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,Z5173,Z960,Z960⟩,⟨Z1824,Z5845,Z1824,Z1824⟩,⟨Z2670,(R (R Z7436 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4283 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1122 88),Z5296,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2046,(R (R Z6332 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2946,Z7710,Z2946,Z2946⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4631 u39 39) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1343,Z5448,Z1343,Z1343⟩,⟨(R u45 Z2306 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u76 Z593 76),(R Z4885 u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1495 93),Z5632,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z997,(R Z5204 u120 120),Z997,Z997⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨Z2746,(R (R Z7456 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z270,Z4386,Z270,Z270⟩,⟨(R u88 Z1175 88),Z5347,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z2110 109),Z6440,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R Z7765 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4753,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z5492,Z1368,Z1368⟩,⟨(R u45 Z2331 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3335⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5073,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1024,Z5228,Z1024,Z1024⟩,⟨Z1936,(R Z6100 u64 64),Z1936,Z1936⟩,⟨(R Z2783 u120 120),(R (R Z7479 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z294,Z4462,Z294,Z294⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5382 u39 39) u103 103),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2182,Z6552,Z2182,Z2182⟩,⟨(R Z3049 u124 124),(R Z7811 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z497 76),Z4801,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1411,Z5554,Z1411,Z1411⟩,⟨(R u109 Z2365 109),(R Z6838 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3395⟩,⟨⟨(R Z772 u80 80),Z5106,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5766 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,Z5155,Z923,Z923⟩,⟨Z1765,(R (R Z5818 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z166 u12 12),Z4194,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1095,(R (R Z5277 u39 39) u103 103),Z1095,Z1095⟩,⟨Z1971,(R (R Z6296 u16 16) u80 80),Z1971,Z1971⟩,⟨(R (R Z2864 u24 24) u64 64),Z7607,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z343,Z4602,Z343,Z343⟩,⟨Z1318,Z5431,Z1318,Z1318⟩,⟨(R u108 Z2279 108),(R Z6670 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3197⟩,⟨⟨(R u76 Z542 76),(R (R Z4860 u39 39) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5613 u120 120),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨Z2469,(R Z6882 u64 64),Z2469,Z2469⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5181,Z971,Z971⟩,⟨Z1831,(R Z5858 u120 120),Z1831,Z1831⟩,⟨(R Z2678 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z244,Z4317,Z244,Z244⟩,⟨(R u88 Z1133 88),(R Z5308 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2050,(R (R Z6340 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2953,(R Z7729 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u88 Z389 88),Z4650,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1349,(R (R Z5473 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u109 Z2315 109),Z6770,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5058,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1500,Z5641,Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z5210,Z1004,Z1004⟩,⟨(R u108 Z1858 108),Z6020,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2751,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z281,(R Z4406 u120 120),Z281,Z281⟩,⟨(R u88 Z1181 88),(R (R Z5355 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2133,Z6500,Z2133,Z2133⟩,⟨(R Z2996 u124 124),Z7772,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z466,Z4766,Z466,Z466⟩,⟨Z1376,(R Z5499 u120 120),Z1376,Z1376⟩,⟨(R u45 Z2336 45),Z6797,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3352⟩,⟨⟨(R Z695 u16 16),Z5082,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z5687,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2528 49),Z7120,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,Z5233,Z1030,Z1030⟩,⟨Z1946,Z6152,Z1946,Z1946⟩,⟨Z2787,(R (R Z7483 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z298,Z4486,Z298,Z298⟩,⟨Z1254,(R (R Z5390 u39 39) u103 103),Z1254,Z1254⟩,⟨(R Z2210 u44 44),Z6580,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3056 60),(R Z7817 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4811,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1415,(R (R Z5560 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u45 Z2386 45),Z6845,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3417⟩,⟨⟨Z830,Z5110,Z830,Z830⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5789 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z5160,Z931,Z931⟩,⟨(R Z1813 u103 103),(R (R (R Z5824 u39 39) u103 103) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R (R Z7417 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4224 u39 39) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1112,Z5283,Z1112,Z1112⟩,⟨Z1975,(R (R Z6312 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u49 Z2895 49),(R Z7626 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4623 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1327,Z5436,Z1327,Z1327⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6688 u64 64),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3206⟩,⟨⟨(R u76 Z546 76),(R Z4872 u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1487 93),Z5620,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2478 108),Z6907,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,Z5193,Z984,Z984⟩,⟨(R u108 Z1846 108),Z5964,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2688 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z258,(R (R Z4338 u39 39) u103 103),Z258,Z258⟩,⟨Z1140,Z5318,Z1140,Z1140⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z2962 60),Z7738,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u88 Z398 88),Z4666,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1354,Z5479,Z1354,Z1354⟩,⟨(R u109 Z2320 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3319⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5063,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5663,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u113 Z2515 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R Z1015 u24 24),Z5216,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u108 Z1862 108),(R (R Z6044 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2757,(R (R Z7465 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z286,(R (R Z4440 u39 39) u103 103),Z286,Z286⟩,⟨Z1193,Z5361,Z1193,Z1193⟩,⟨(R Z2159 u44 44),Z6520,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7786 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4774,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1388,Z5516,Z1388,Z1388⟩,⟨(R u109 Z2357 109),Z6809,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩,⟨⟨(R Z719 u80 80),Z5089,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5696,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2532 49),(R Z7166 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4158 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1034 88),(R (R Z5239 u39 39) u103 103),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1951,Z6212,Z1951,Z1951⟩,⟨(R Z2810 u39 39),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z305,Z4493,Z305,Z305⟩,⟨Z1278,(R (R Z5395 u39 39) u103 103),Z1278,Z1278⟩,⟨(R u108 Z2221 108),Z6596,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7839 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z512,Z4821,Z512,Z512⟩,⟨(R u60 Z1422 60),Z5567,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2412 109),Z6853,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5121,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,(R (R Z5794 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2587 49),Z7345,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R Z5167 u39 39) u103 103),Z936,Z936⟩,⟨Z1818,(R (R (R Z5833 u39 39) u103 103) u120 120),Z1818,Z1818⟩,⟨(R u60 Z2646 60),(R (R Z7421 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u76 Z185 76),Z4258,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1117 u24 24),(R (R (R Z5288 u39 39) u103 103) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2042,(R (R Z6320 u16 16) u80 80),Z2042,Z2042⟩,⟨(R u113 Z2927 113),Z7702,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,(R (R Z4627 u39 39) u103 103),Z357,Z357⟩,⟨Z1335,Z5441,Z1335,Z1335⟩,⟨(R u45 Z2301 45),(R Z6700 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z555,(R (R Z4878 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1491 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2497 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨Z1850,Z5980,Z1850,Z1850⟩,⟨Z2731,(R (R Z7451 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z264,(R Z4354 u120 120),Z264,Z264⟩,⟨Z1161,Z5330,Z1161,Z1161⟩,⟨(R (R Z2081 u103 103) u120 120),Z6412,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2978,Z7746,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z420 1),(R Z4678 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,(R (R Z5486 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2326 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5067,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5674,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,Z5223,Z1019,Z1019⟩,⟨(R u109 Z1905 109),Z6080,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R (R Z7475 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z290,Z4446,Z290,Z290⟩,⟨(R u88 Z1233 88),Z5376,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u108 Z2174 108),(R Z6532 u64 64),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3018 63),(R Z7795 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4780 u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1407,(R (R Z5543 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2361 109),Z6830,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3378⟩,⟨⟨Z724,Z5096,Z724,Z724⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z5761 u39 39) u103 103),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4165,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1050 29),(R Z5243 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1960,(R (R Z6236 u16 16) u80 80),Z1960,Z1960⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7516,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z321,(R (R Z4560 u39 39) u103 103),Z321,Z321⟩,⟨(R u93 Z1292 93),Z5403,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z6624,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7851 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,Z4829,Z531,Z531⟩,⟨Z1441,(R Z5577 u120 120),Z1441,Z1441⟩,⟨(R (R Z2456 u44 44) u64 64),Z6860,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5129,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5800,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R Z7391 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z5136,Z907,Z907⟩,⟨Z1761,Z5809,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4174 u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1082 93),Z5268,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,Z6284,Z1967,Z1967⟩,⟨Z2846,(R Z7587 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z331,Z4594,Z331,Z331⟩,⟨Z1309,(R (R Z5423 u39 39) u103 103),Z1309,Z1309⟩,⟨(R u108 Z2273 108),Z6664,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z537 u12 12),Z4842,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1469 29),Z5592,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6877 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z5176,Z962,Z962⟩,⟨Z1825,(R Z5848 u120 120),Z1825,Z1825⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7438 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4290,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1124 88),(R Z5299 u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2047,(R (R Z6333 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u60 Z2947 60),(R Z7711 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z380,(R (R Z4632 u39 39) u103 103),Z380,Z380⟩,⟨Z1344,Z5449,Z1344,Z1344⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6733 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨(R u76 Z594 76),Z4887,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1497 93),(R Z5634 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,Z5206,Z998,Z998⟩,⟨(R u108 Z1855 108),Z6008,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2748,(R (R Z7457 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z275,(R (R Z4390 u39 39) u103 103),Z275,Z275⟩,⟨(R u88 Z1178 88),(R Z5348 u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),(R Z7767 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4760 u39 39) u103 103),Z455,Z455⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨(R u45 Z2332 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3337⟩,⟨⟨Z671,Z5075,Z671,Z671⟩,⟨(R u93 Z1533 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4030,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1026 88),Z5229,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1937,(R (R Z6110 u16 16) u80 80),Z1937,Z1937⟩,⟨(R Z2784 u120 120),(R (R Z7480 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z295,Z4464,Z295,Z295⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),Z5385,(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z2187,Z6560,Z2187,Z2187⟩,⟨(R (R Z3050 u124 124) u127 127),Z7813,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4803,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1412,(R Z5555 u120 120),Z1412,Z1412⟩,⟨Z2382,Z6839,Z2382,Z2382⟩,Z3399⟩,⟨⟨(R Z773 u80 80),(R (R Z5107 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5770 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5157 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R (R Z5819 u39 39) u103 103) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z167 u12 12),Z4202,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1101,Z5278,Z1101,Z1101⟩,⟨Z1972,(R (R Z6300 u16 16) u80 80),Z1972,Z1972⟩,⟨(R (R Z2865 u24 24) u64 64),Z7609,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z347,Z4604,Z347,Z347⟩,⟨Z1321,Z5433,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6672 u64 64),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3199⟩,⟨⟨(R u76 Z543 76),(R Z4864 u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1484 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2472 108),(R Z6883 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R Z5183 u120 120),Z979,Z979⟩,⟨Z1834,(R Z5864 u120 120),Z1834,Z1834⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨(R u88 Z1134 88),Z5313,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2051 u39 39),(R (R Z6341 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2956,(R Z7731 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u88 Z391 88),Z4651,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1350,Z5474,Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6771,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z5059,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R Z5643 u120 120),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u113 Z2512 113),Z6988,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5213,Z1005,Z1005⟩,⟨(R u108 Z1859 108),Z6024,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2753,(R (R Z7462 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z282,Z4422,Z282,Z282⟩,⟨(R u88 Z1182 88),Z5357,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2136,Z6504,Z2136,Z2136⟩,⟨Z2997,Z7773,Z2997,Z2997⟩⟩,⟨⟨Z476,Z4770,Z476,Z476⟩,⟨Z1380,Z5501,Z1380,Z1380⟩,⟨(R u45 Z2337 45),Z6800,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3353⟩,⟨⟨Z714,Z5083,Z714,Z714⟩,⟨(R u93 Z1590 93),Z5688,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z7127 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z5235,Z1031,Z1031⟩,⟨Z1947,Z6184,Z1947,Z1947⟩,⟨(R u63 Z2789 63),(R (R Z7484 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z299,Z4488,Z299,Z299⟩,⟨(R u29 Z1255 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),Z6584,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3061 60),Z7834,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z502,Z4816,Z502,Z502⟩,⟨(R u60 Z1417 60),(R (R Z5561 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6847 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5113,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5790 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z5163,Z932,Z932⟩,⟨(R Z1814 u103 103),(R (R Z5826 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 Z2637 60),(R (R Z7418 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u76 Z178 76),Z4226,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1113,(R (R Z5285 u39 39) u103 103),Z1113,Z1113⟩,⟨Z1976,(R (R Z6314 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u49 Z2902 49),(R Z7629 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4624 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1328,Z5437,Z1328,Z1328⟩,⟨(R u45 Z2297 45),Z6692,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3207⟩,⟨⟨(R u76 Z547 76),Z4874,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1488 93),(R Z5621 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2485 u80 80),(R (R Z6932 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,Z5194,Z985,Z985⟩,⟨Z1847,Z5968,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z261,Z4349,Z261,Z261⟩,⟨Z1146,Z5322,Z1146,Z1146⟩,⟨(R Z2078 u103 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2964,(R Z7740 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z401 u80 80),Z4667,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1355,(R (R Z5481 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2322 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5064,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1505 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z7060,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1016 88),Z5217,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1863,Z6052,Z1863,Z1863⟩,⟨Z2768,(R (R Z7466 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z287,Z4442,Z287,Z287⟩,⟨Z1200,Z5373,Z1200,Z1200⟩,⟨(R u108 Z2164 108),Z6524,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7790 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4775,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1391,(R (R Z5524 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u109 Z2358 109),Z6810,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3372⟩,⟨⟨(R Z720 u80 80),Z5090,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R Z5698 u120 120),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32)⟩,⟨(R u113 Z2549 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4159 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,Z5240,Z1039,Z1039⟩,⟨Z1954,Z6216,Z1954,Z1954⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z308,Z4495,Z308,Z308⟩,⟨(R u93 Z1281 93),Z5397,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2223 108),(R Z6600 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7841 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z524,(R Z4822 u120 120),Z524,Z524⟩,⟨(R u32 Z1424 32),Z5572,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2421 109),(R Z6855 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5122,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,⟨(R u49 Z2588 49),Z7354,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R (R (R Z5168 u39 39) u103 103) u120 120),Z941,Z941⟩,⟨Z1819,(R Z5839 u120 120),Z1819,Z1819⟩,⟨Z2647,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u76 Z187 76),Z4274,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1118 u24 24),(R (R Z5290 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2043,(R (R Z6326 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z7707,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z360,(R (R Z4628 u39 39) u103 103),Z360,Z360⟩,⟨Z1337,Z5445,Z1337,Z1337⟩,⟨(R u45 Z2302 45),Z6704,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z557,(R (R (R Z4879 u39 39) u103 103) u120 120),Z557,Z557⟩,⟨(R u93 Z1492 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2500 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z5199,Z991,Z991⟩,⟨Z1851,Z5988,Z1851,Z1851⟩,⟨Z2734,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z265,Z4361,Z265,Z265⟩,⟨Z1167,Z5335,Z1167,Z1167⟩,⟨(R Z2082 u120 120),Z6416,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2979,(R Z7747 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),Z4686,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z5488,Z1359,Z1359⟩,⟨(R u109 Z2328 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3327⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5068,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),Z5675,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4018 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1020 88),Z5225,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u109 Z1906 109),Z6084,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R (R Z7476 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z291,Z4450,Z291,Z291⟩,⟨(R u88 Z1239 88),Z5377,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u108 Z2176 108),Z6536,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7796 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z491,Z4782,Z491,Z491⟩,⟨Z1408,(R (R Z5551 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2362 109),Z6831,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3382⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z5097,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z5762 u39 39) u103 103),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩⟩,⟨⟨⟨Z139,Z4166,Z139,Z139⟩,⟨Z1065,Z5245,Z1065,Z1065⟩,⟨Z1961,Z6252,Z1961,Z1961⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7521 u64 64),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z323 u39 39),Z4568,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1293 93),(R Z5408 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R Z6628 u64 64),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7852 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4830 u39 39) u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1442 76),Z5579,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6861,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3464⟩,⟨⟨Z883,(R (R Z5130 u39 39) u103 103),Z883,Z883⟩,⟨Z1750,Z5802,Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z920,Z5148,Z920,Z920⟩,⟨Z1762,(R Z5812 u120 120),Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z164,Z4182,Z164,Z164⟩,⟨(R u93 Z1083 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,Z6288,Z1968,Z1968⟩,⟨Z2852,Z7589,Z2852,Z2852⟩⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨Z1316,Z5426,Z1316,Z1316⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6668,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u76 Z539 76),Z4844,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2466 108),Z6879,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z5178,Z967,Z967⟩,⟨Z1828,(R Z5853 u120 120),Z1828,Z1828⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7439 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4298 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1125 88),Z5301,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2048,(R (R Z6336 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u60 Z2949 60),(R Z7722 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4634 u39 39) u103 103) u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1347,Z5452,Z1347,Z1347⟩,⟨(R u109 Z2313 109),(R Z6747 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4896,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1498 93),Z5638,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,Z5208,Z999,Z999⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨Z2749,(R (R Z7458 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z276,Z4398,Z276,Z276⟩,⟨(R u88 Z1179 88),Z5350,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z2122 109),(R Z6448 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),(R Z7768 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z459,Z4761,Z459,Z459⟩,⟨Z1370,(R Z5495 u120 120),Z1370,Z1370⟩,⟨(R u45 Z2333 45),Z6793,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339⟩,⟨⟨(R Z692 u16 16),Z5078,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1027 88),Z5230,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1940,Z6136,Z1940,Z1940⟩,⟨Z2785,(R (R Z7481 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z296,Z4478,Z296,Z296⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),(R Z5386 u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R Z3051 u127 127),(R Z7814 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4805 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1413,Z5557,Z1413,Z1413⟩,⟨(R u45 Z2383 45),Z6840,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3412⟩,⟨⟨(R Z774 u80 80),Z5108,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5779 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z5158,Z927,Z927⟩,⟨Z1789,(R (R Z5821 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z172 76),Z4218,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1102,Z5279,Z1102,Z1102⟩,⟨Z1973,(R (R Z6308 u16 16) u80 80),Z1973,Z1973⟩,⟨(R (R Z2866 u24 24) u64 64),Z7610,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4606 u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6676,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3202⟩,⟨⟨(R u76 Z544 76),(R (R Z4868 u39 39) u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1485 93),Z5618,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2473 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5185,Z980,Z980⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7444 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z249,Z4321,Z249,Z249⟩,⟨(R u88 Z1135 88),Z5314,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2053 u39 39),(R (R Z6342 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z2958 60),(R Z7732 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z392,Z4652,Z392,Z392⟩,⟨Z1351,Z5475,Z1351,Z1351⟩,⟨(R u109 Z2318 109),(R Z6778 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨(R u76 Z605 76),Z5060,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5645,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u113 Z2513 113),Z7012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,(R (R Z5214 u39 39) u103 103),Z1009,Z1009⟩,⟨Z1860,Z6036,Z1860,Z1860⟩,⟨Z2754,(R (R Z7463 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z284,Z4434,Z284,Z284⟩,⟨(R u88 Z1183 88),Z5358,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,⟨(R Z2998 u124 124),Z7774,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z477,Z4771,Z477,Z477⟩,⟨(R Z1382 u31 31),(R (R Z5513 u39 39) u103 103),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2338 45),(R Z6805 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3355⟩,⟨⟨Z715,(R Z5084 u120 120),Z715,Z715⟩,⟨(R u93 Z1591 93),Z5693,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),Z7147,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1032 88),Z5237,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1948,Z6192,Z1948,Z1948⟩,⟨(R u63 Z2792 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z300,Z4490,Z300,Z300⟩,⟨(R u29 Z1260 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 Z2217 108),Z6588,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3067 60),(R Z7836 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z504,Z4817,Z504,Z504⟩,⟨(R u32 Z1418 32),(R (R (R Z5562 u39 39) u103 103) u120 120),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u45 Z2395 45),Z6848,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3424⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5119 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R Z5791 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R (R Z5165 u39 39) u103 103),Z933,Z933⟩,⟨Z1815,(R (R (R Z5828 u39 39) u103 103) u120 120),Z1815,Z1815⟩,⟨(R u60 Z2639 60),(R (R Z7419 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u76 Z181 76),Z4254,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1114,(R (R Z5286 u39 39) u103 103),Z1114,Z1114⟩,⟨Z2030,(R (R Z6316 u16 16) u80 80),Z2030,Z2030⟩,⟨(R Z2916 u61 61),Z7689,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z353,(R (R Z4625 u39 39) u103 103),Z353,Z353⟩,⟨Z1330,Z5438,Z1330,Z1330⟩,⟨(R u45 Z2298 45),Z6696,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3208⟩,⟨⟨(R u76 Z548 76),(R (R Z4876 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1489 93),Z5623,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,Z5195,Z986,Z986⟩,⟨Z1848,(R (R Z5970 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z262,Z4350,Z262,Z262⟩,⟨Z1148,(R Z5323 u120 120),Z1148,Z1148⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2965,Z7743,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z4668,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R Z5482 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2323 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5065 u39 39) u103 103),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5672 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1017,(R Z5218 u120 120),Z1017,Z1017⟩,⟨(R u108 Z1864 108),Z6060,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2769,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z288,Z4444,Z288,Z288⟩,⟨(R u88 Z1228 88),(R (R Z5374 u39 39) u103 103),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2165 108),Z6528,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7792,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4776 u39 39) u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1394,Z5527,Z1394,Z1394⟩,⟨(R u109 Z2359 109),Z6812,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3373⟩,⟨⟨(R Z721 u80 80),(R (R Z5094 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R Z5753 u39 39) u103 103),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4160 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z5241,Z1042,Z1042⟩,⟨Z1956,Z6228,Z1956,Z1956⟩,⟨(R (R Z2835 u120 120) u127 127),Z7490,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z314,Z4506,Z314,Z314⟩,⟨(R u93 Z1286 93),Z5398,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2224 108),Z6608,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7842 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z525,Z4824,Z525,Z525⟩,⟨(R u60 (R u32 Z1426 32) 60),(R Z5573 u120 120),(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6858,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5123 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5797,Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z7362,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z957,(R (R Z5170 u39 39) u103 103),Z957,Z957⟩,⟨Z1821,Z5841,Z1821,Z1821⟩,⟨(R u60 Z2648 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z190,Z4275,Z190,Z190⟩,⟨(R Z1119 u24 24),Z5292,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2044,(R (R Z6328 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u113 Z2933 113),Z7708,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,(R (R Z4629 u39 39) u103 103),Z366,Z366⟩,⟨Z1341,(R (R Z5446 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u45 Z2303 45),(R Z6708 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z558,(R (R Z4881 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R (R Z5200 u39 39) u103 103),Z992,Z992⟩,⟨(R u108 Z1852 108),Z5992,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2742,(R (R Z7453 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z267,Z4362,Z267,Z267⟩,⟨(R (R Z1170 u24 24) u31 31),Z5338,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R Z7758 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z4687,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5489,Z1360,Z1360⟩,⟨Z2329,(R (R Z6789 u16 16) u80 80),Z2329,Z2329⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5069 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z5678,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2522,(R (R Z7074 u16 16) u80 80),Z2522,Z2522⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4019 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1021 88),Z5226,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1920 u103 103),Z6092,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),(R (R Z7477 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z292,Z4452,Z292,Z292⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z5378 u120 120),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u108 Z2177 108),Z6540,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7807 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z495,Z4789,Z495,Z495⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z6833,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3385⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5100,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5763 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z4168,Z141,Z141⟩,⟨(R u93 Z1070 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,Z6256,Z1962,Z1962⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7556 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4573 u120 120),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1299 93),Z5410,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2269 108),Z6656,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z534 u12 12),Z4833,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u76 Z1447 76),(R Z5582 u120 120),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6862 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3465⟩,⟨⟨Z894,Z5131,Z894,Z894⟩,⟨Z1756,(R Z5803 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2603 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25590 ok25590)
