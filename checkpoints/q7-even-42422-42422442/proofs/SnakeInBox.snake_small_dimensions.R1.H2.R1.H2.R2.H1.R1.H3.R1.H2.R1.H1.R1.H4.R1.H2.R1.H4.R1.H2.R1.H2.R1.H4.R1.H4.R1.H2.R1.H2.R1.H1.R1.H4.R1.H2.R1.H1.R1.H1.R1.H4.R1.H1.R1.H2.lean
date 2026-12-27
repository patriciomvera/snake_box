import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s25110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962706092076) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 17181138976) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 8707754997987748134934) (lf 5436448841) (lf 5436448841)) (lf 13724936101521842143284)) (node (node (lf 9887797112474035109892) (lf 6715425574329711493144) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651925158) (lf 1130538758749208632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145634328) (lf 140753326932000) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2089087)) (node (node (lf 47832446984211) (lf 138551887888456) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685058221) (lf 1153011673955860492) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 1153030367398641702) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391789)) (node (node (lf 1368103) (lf 140754333827084) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 7231862348601457147924) (lf 7047028807) (lf 7047028807)) (node (lf 1908965) (lf 9076843027138708570180) (lf 1908965) (lf 1908965)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 112162266251316) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 1130533259848810532) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 882795691481792544) (lf 1744981) (lf 1744981)) (lf 13798732086116386258998)) (node (node (lf 3154239499) (lf 6641602571436743295004) (lf 3154239499) (lf 3154239499)) (node (lf 12416639157) (lf 1062958374113345606) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 7674638258362913259556) (lf 1827027) (lf 1827027)) (lf 17249067233)) (node (node (lf 963870386017198214) (lf 7527172396562072010796) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325175) (lf 1153055654421626892) (lf 17114325175) (lf 17114325175)) (node (lf 133056612319460) (lf 9002902917461288992816) (lf 133056612319460) (lf 133056612319460)) (lf 3473729)) (node (node (lf 1908903) (lf 1071941932995690510) (lf 1908903) (lf 1908903)) (node (lf 630859) (lf 8560172037099036901396) (lf 630859) (lf 630859)) (node (lf 139104127590573) (lf 9076861042636729712710) (lf 139104127590573) (lf 139104127590573)) (lf 3506557))) (node (node (node (lf 2617368583) (lf 112163608428616) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 1071947981182058534) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 140749299908640) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577896633)) (node (node (lf 29139004465171) (lf 112161729380396) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558540946620442) (lf 1062977065811017832) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 8781532974780047196196) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 101165338640532) (lf 7379562420672666271798) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620096901296) (lf 6493992582353198022670) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676933) (lf 7674728341350577111096) (lf 15906676933) (lf 15906676933)) (lf 3490125)) (node (node (lf 1417261) (lf 1130531059751780372) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1107967979624333334) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654017663206) (lf 9076897092324469669996) (lf 139654017663206) (lf 139654017663206)) (lf 112160387203096))) (node (node (node (lf 1646727) (lf 85772107743256) (lf 1646727) (lf 1646727)) (node (lf 1499191) (lf 1062946279485440048) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 936857579513495584) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089211)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (node (lf 9224227824150015983770) (lf 140754334679156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 8707908128071660404772) (lf 1826911) (lf 1826911)) (lf 3473693)) (node (node (lf 35736342732825) (lf 698136016963354636) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 9076861011850404134926) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 9076861034940148318264) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 8707709976289488486564) (lf 1062934734277804054) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1153018271696814102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657385143260479568) (lf 1409068)))) (node (node (node (node (lf 155659) (lf 138550008840236) (lf 155659) (lf 155659)) (node (lf 8781505959783715651726) (lf 792723704772952100) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329734856) (lf 9076734915458884042774) (lf 123159329734856) (lf 123159329734856)) (lf 139104664576181)) (node (node (lf 112710479093899) (lf 7896071238244798824472) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 936856485035114564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 140753998102560) (lf 778333) (lf 778333)) (lf 14093884496544365527102)) (node (node (lf 10256777044238889312274) (lf 117661971955796) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 16980091053) (lf 8560081960708442816524) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668560) (lf 1153051258119880742) (lf 140752589668560) (lf 140752589668560)) (lf 3424565)) (node (node (lf 1324114369164140550) (lf 1130493675953225742) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7047094345) (lf 9076536755975767752724) (lf 7047094345) (lf 7047094345)) (node (lf 15906726091) (lf 8560226107782356140102) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 1155205) (lf 139650057355316) (lf 1155205) (lf 1155205)) (node (lf 12282405043) (lf 140754334023716) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1107975676205760544) (lf 64327135043605) (lf 64327135043605)) (lf 16577880279)) (node (node (lf 11678113930) (lf 7896017197248293535772) (lf 11678113930) (lf 11678113930)) (node (lf 1515703) (lf 1130537660177088582) (lf 1515703) (lf 1515703)) (node (lf 1728715) (lf 9076590807967389319204) (lf 1728715) (lf 1728715)) (lf 17249050817)) (node (node (lf 1677910037) (lf 7379562416274619760686) (lf 1677910037) (lf 1677910037)) (node (lf 35737953509409) (lf 6051207674188580175886) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047258181) (lf 8707800048277673082928) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 1908901) (lf 1130485979774369812) (lf 1908901) (lf 1908901)) (node (lf 128656552321162) (lf 9002902902068126203924) (lf 128656552321162) (lf 128656552321162)) (node (lf 1135037413930598572) (lf 1153055658313941062) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408255))) (node (node (node (lf 4765048839) (lf 138551887888456) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 140754334040102) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839052823) (lf 1044936275599491104) (lf 5839052823) (lf 5839052823)) (lf 17248985321)) (node (node (lf 46732801187861) (lf 139649520484396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548443) (lf 1130538761970434152) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 7674737337554715590692) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 1269907) (lf 9371846809433940754486) (lf 1269907) (lf 1269907)) (node (lf 11953940561512800755716) (lf 7674584203072756809742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369543845) (lf 9076680890955053170744) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 59926672416805) (lf 1130537656821645332) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301381) (lf 6789140491931134230550) (lf 121510062301381) (lf 121510062301381)) (lf 139654017630382) (lf 138548666662936))) (node (node (node (lf 1646745) (lf 94568200896536) (lf 1646745) (lf 1646745)) (node (lf 31339772698647) (lf 1098975073886666779) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 140750776483872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050675347548)) (node (node (lf 99516339626117) (lf 105565330604086) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575901) (lf 6051198665889813790732) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 1153055656032239652) (lf 778327) (lf 778327)) (lf 3195173)) (node (node (lf 1351717) (lf 747682759690207244) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 828743699054985236) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 7674737355146901635140) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 8707709976289488437388) (lf 1130538756467507222) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449665551) (lf 8560117995003019984918) (lf 7449665551) (lf 7449665551)) (lf 7986913395) (lf 1572928)))) (node (node (node (node (lf 1204357) (lf 109962840309806) (lf 1204357) (lf 1204357)) (node (lf 35737416622125) (lf 1130511269615927332) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1153049058022850582) (lf 1728595) (lf 1728595)) (lf 16443547861)) (node (node (lf 112711552835717) (lf 98966515908636) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953558553) (lf 1062957274601717828) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 7305658340891777351716) (lf 778267) (lf 778267)) (lf 9445881521099734106334)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592303) (lf 7305793435686459179020) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 7674728336952530599984) (lf 942183) (lf 942183)) (lf 3227961)) (node (node (lf 15503581351) (lf 1130500273023090702) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035271) (lf 8707655917696434176020) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389501005) (lf 9076734941847163109446) (lf 8389501005) (lf 8389501005)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 123157516910646) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 882796796832153638) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 1071947978161569824) (lf 134705007206597) (lf 134705007206597)) (lf 17114783927)) (node (node (lf 1543675923) (lf 9298059818845317169180) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 1130531063778312272) (lf 1515701) (lf 1515701)) (node (lf 1663131) (lf 7674674287159932289060) (lf 1663131) (lf 1663131)) (lf 3162371)) (node (node (lf 31338296188949) (lf 8264961099116549947444) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806208975238511067168) (lf 747675606019473422) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852564549) (lf 8781695110963702595632) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 1044936280432230564) (lf 792718756500865044) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388872717) (lf 9076843000750429503508) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8781713142954398154832) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 1630343) (lf 138552156323916) (lf 1630343) (lf 1630343)) (node (lf 134702859460757) (lf 1130511270421233712) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 140749836845088) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140753999134904)) (node (node (lf 86321931657363) (lf 123156980039726) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564827) (lf 1108015258624950299) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 9076689887159191650340) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 85837127663781805736280084) (lf 7822338327135587500096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840344261) (lf 9002749776382260445198) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 8707755016679445807160) (lf 7047274567) (lf 7047274567)) (lf 3211609)) (node (node (lf 90671650296583557193433100) (lf 1130494776001740822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 8560027923010472411158) (lf 130306960629957) (lf 130306960629957)) (lf 7449976881) (lf 95667980976156))) (node (node (node (lf 9597722763) (lf 109961363914776) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 1130511270958104632) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 1098992666072973344) (lf 6510272585) (lf 6510272585)) (lf 114852565098911132447113276)) (node (node (lf 6641530511650192507012) (lf 112163071557696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389107765) (lf 792710503452639244) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 7305793449980110340134) (lf 17114603743) (lf 17114603743)) (lf 3326245)) (node (node (lf 1315106070263537668) (lf 891797947766325260) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 126457260597382) (lf 1044916484389994516) (lf 126457260597382) (lf 126457260597382)) (node (lf 15503777959) (lf 9002902928456405270596) (lf 15503777959) (lf 15503777959)) (lf 3211625)) (node (node (lf 61026184060967) (lf 137999849668640) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879407022094) (lf 9076626829067826954262) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577880275) (lf 1753174)))) (node (node (node (node (lf 80273610948740) (lf 123156980039726) (lf 80273610948740) (lf 80273610948740)) (node (lf 1369129474381430828) (lf 1130517866685792292) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 1153056754604359702) (lf 14295916691) (lf 14295916691)) (lf 139104664330421)) (node (node (lf 918828891447050372) (lf 116558702215196) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405158271937314840) (lf 936857584546742342) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810643) (lf 1153012775078117412) (lf 1810643) (lf 1810643)) (lf 9408965512754617893054)) (node (node (lf 819738705199775878) (lf 139654889193596) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953575607) (lf 8781695091172493295628) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 7674737344151785357360) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 1035927981531652230) (lf 1130512367651176462) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399365) (lf 8781478922788425629716) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639757) (lf 9003056051943247773766) (lf 139104127639757) (lf 139104127639757)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 112163071557696) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579237) (lf 1130517866820010022) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 1044931877552914464) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310192311)) (node (node (lf 14161207443) (lf 95669054717996) (lf 14161207443) (lf 14161207443)) (node (lf 12953526425) (lf 1130534362313244752) (lf 12953526425) (lf 12953526425)) (node (lf 6510321741) (lf 7305793448880598712356) (lf 6510321741) (lf 6510321741)) (lf 3227907)) (node (node (lf 10268893333) (lf 8265042163909842763828) (lf 10268893333) (lf 10268893333)) (node (lf 9445602264933595545776) (lf 936826793187606542) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443580645) (lf 1153051258790969392) (lf 16443580645) (lf 16443580645)) (lf 3260743)) (node (node (lf 15772000427) (lf 1130511268542185492) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 891795194289324054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 1153055658985029712) (lf 8523735143) (lf 8523735143)) (lf 98966247473176))) (node (node (node (lf 13355901063) (lf 139652204838996) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 1130517867491098672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1062957271447273504) (lf 122609976533143) (lf 122609976533143)) (lf 2056315)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056371) (lf 140754334613612) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 8781587017975575740452) (lf 16980353229) (lf 16980353229)) (lf 3293463)) (node (node (lf 990878240020267148) (lf 9372081002112122585152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954875284611965060) (lf 1153022669206519822) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7986798663) (lf 1153030368606601272) (lf 7986798663) (lf 7986798663)) (lf 3359067)) (node (node (lf 130304007577741) (lf 1130511268676403222) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1153012774138593302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315726417) (lf 109961632350236))) (node (node (node (lf 1155085) (lf 139648178307096) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 1130531062167699512) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 1071984262045827104) (lf 6510256153) (lf 6510256153)) (lf 9445872513900345131196)) (node (node (lf 7822230220957683957892) (lf 138551351017536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559221) (lf 1107962482066194444) (lf 12953559221) (lf 12953559221)) (node (lf 6510223393) (lf 7674737338654227218470) (lf 6510223393) (lf 6510223393)) (lf 3260711)) (node (node (lf 15369412773) (lf 1130531059214909452) (lf 15369412773) (lf 15369412773)) (node (lf 4899528773) (lf 140747420729364) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 8707800059272789360708) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3285391)) (node (node (lf 97318524477583) (lf 129752774836256) (lf 97318524477583) (lf 97318524477583)) (node (lf 663629) (lf 9076680872263355498518) (lf 663629) (lf 663629)) (lf 68727329169461) (lf 95669054717996))))) (node (node (node (node (node (lf 155653) (lf 112161729380396) (lf 155653) (lf 155653)) (node (lf 7010555477762724118670) (lf 17181925408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 8781541974282720559126) (lf 6510223437) (lf 6510223437)) (lf 16980549875)) (node (node (lf 9887797121270128132100) (lf 7822230218754297856024) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925142) (lf 140754334187576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549285556453179416) (lf 1108016358136594464) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 14093884496544902529118)) (node (node (lf 47832446984199) (lf 139651399532616) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685058205) (lf 8560036924712169029644) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 1153035864956862502) (lf 123709958095056) (lf 123709958095056)) (lf 3457325)) (node (node (lf 1324087980348203014) (lf 1130485979371716622) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5436416069) (lf 7305649324896429572116) (lf 5436416069) (lf 5436416069)) (node (lf 1908937) (lf 9076861041537218084932) (lf 1908937) (lf 1908937)) (lf 3195253))) (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (node (lf 105564995961004) (lf 1130534359360454692) (lf 105564995961004) (lf 105564995961004)) (node (lf 7852433477) (lf 891802890870751264) (lf 7852433477) (lf 7852433477)) (lf 13798700558169410289718)) (node (node (lf 1215997189164187654) (lf 7084360458003596869660) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 106115288719513) (lf 1130533262130511942) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 8560081973902582349860) (lf 1827019) (lf 1827019)) (lf 17249067201)) (node (node (lf 963870385950048390) (lf 7084369475098456277038) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 666610812324053006) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 9076689893756261417008) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 1450149) (lf 1130534357884059662) (lf 1450149) (lf 1450149)) (node (lf 15772262603) (lf 9076680871163843870740) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 1153051260267364422) (lf 130307497500845) (lf 130307497500845)) (lf 3539325))) (node (node (node (lf 4764852231) (lf 116561655005256) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 1130534359494672422) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 882806686598234144) (lf 1761367) (lf 1761367)) (lf 17249001705)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564861) (lf 1130533264412213352) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9002893903664964468772) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 237595) (lf 7822284278442500816950) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 6789140487533087719438) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8560172056890246201400) (lf 15906676901) (lf 15906676901)) (lf 3359055)) (node (node (lf 26941055131661) (lf 1062934734143586324) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 140747554947094) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 1153055660864077932) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 116558433779736))) (node (node (node (lf 1253509) (lf 6641530511643681980440) (lf 1253509) (lf 1253509)) (node (lf 31339772796967) (lf 1130533260654116912) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 1044943972181000224) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056435)) (node (node (lf 99516071190661) (lf 123157382692916) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548349) (lf 140754334695542) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 8781695104366632828964) (lf 6510338135) (lf 6510338135)) (lf 3490077)) (node (node (lf 53328528777241) (lf 698139315498287116) (lf 53328528777241) (lf 53328528777241)) (node (lf 5839069255) (lf 675621310113693716) (lf 5839069255) (lf 5839069255)) (node (lf 15638257863) (lf 1153051259327840312) (lf 15638257863) (lf 15638257863)) (lf 3375457)) (node (node (lf 8707655931444491223180) (lf 1130533258909286422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747527) (lf 7231952421693516349462) (lf 7449747527) (lf 7449747527)) (lf 1657385143260479536) (lf 1425454)))) (node (node (node (node (lf 1161938600137375748) (lf 139649520484396) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8781505959783715618958) (lf 1130500274499485732) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027423944) (lf 1153035863883120662) (lf 14027423944) (lf 14027423944)) (lf 16980549861)) (node (node (lf 112711552835723) (lf 9371810764144247308312) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 1130517868833275972) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 6494001601647080685604) (lf 761939) (lf 761939)) (lf 115457101795695841518534718)) (node (node (lf 84023517546404981246148614) (lf 123159530176596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091037) (lf 1153018271025725452) (lf 16980091037) (lf 16980091037)) (node (lf 140752589652176) (lf 1153055656166457382) (lf 140752589652176) (lf 140752589652176)) (lf 3424567)) (node (node (lf 10847144912193109417990) (lf 747682759824424974) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 1153011674492731412) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 8707800060372300988486) (lf 15906726059) (lf 15906726059)) (lf 3277175))) (node (node (node (lf 1220741) (lf 105565330604086) (lf 1220741) (lf 1220741)) (node (lf 12148170899) (lf 792724804284579878) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 140748494503968) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577880247)) (node (node (lf 11678113926) (lf 9297969746852769595420) (lf 11678113926) (lf 11678113926)) (node (lf 12416639129) (lf 1130538759688732742) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1153018272636338212) (lf 2056403) (lf 2056403)) (lf 141304224555201)) (node (node (lf 31338296188951) (lf 7822320302841473335342) (lf 31338296188951) (lf 31338296188951)) (node (lf 11806208975238779568176) (lf 7305586271203111387150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 8781587024572645507120) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 1515697) (lf 738675560972320788) (lf 1515697) (lf 1515697)) (node (lf 1679437) (lf 1153030366190682132) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 1153056757825585222) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3441023))) (node (node (node (lf 1171591) (lf 139651399532616) (lf 1171591) (lf 1171591)) (node (lf 134702322573461) (lf 828759098861748272) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 1062950674377408544) (lf 7986667543) (lf 7986667543)) (lf 17248985273)) (node (node (lf 83418980732527781374738436) (lf 100067235512366) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2056381) (lf 140754334580840) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 8560181053094384680996) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 1269899) (lf 7822320312737077985344) (lf 1269899) (lf 1269899)) (node (lf 11953940565910847266820) (lf 8560027918612425900046) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9003074085041038983332) (lf 1153029269094957112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599)) (node (node (lf 33538393350157) (lf 1130538756333289492) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323589) (lf 7231862349700968775702) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983726) (lf 139648178307096))) (node (node (node (lf 109961364422788) (lf 95667712540696) (lf 109961364422788) (lf 109961364422788)) (node (lf 65424767508519) (lf 1130537658700693552) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272597) (lf 1044949469739221024) (lf 6510272597) (lf 6510272597)) (lf 14020088513050675347516)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389140541) (lf 8707529812508821061644) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 1153018272770555942) (lf 8523604055) (lf 8523604055)) (lf 3227941)) (node (node (lf 1315079681447600132) (lf 1130494775330652172) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127007083520135) (lf 882786895388737556) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911015) (lf 8560181070686570725444) (lf 16040911015) (lf 16040911015)) (lf 3539297)) (node (node (lf 1433647) (lf 140754333909014) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407054918) (lf 8707691947592964833302) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577896691) (lf 1638472)))) (node (node (node (node (lf 1138823) (lf 112161863598126) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 891802896575283236) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 9076861016248450646038) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953542169) (lf 1130534361507938372) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 7674593222366639472676) (lf 680011) (lf 680011)) (lf 9445881521099734106302)) (node (node (lf 100615582834823) (lf 139652339056726) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523358271) (lf 8781532961585907662860) (lf 8523358271) (lf 8523358271)) (node (lf 1594336947366314084) (lf 8560172052492199690288) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3277113)) (node (node (lf 12282290311) (lf 1130504671069667342) (lf 12282290311) (lf 12282290311)) (node (lf 14027399367) (lf 7231952420594004721684) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 1153035867104346182) (lf 8389500973) (lf 8389500973)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 1130511269750145062) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 1107976775717404704) (lf 121510330671253) (lf 121510330671253)) (lf 16577781975)) (node (node (lf 10134659219) (lf 7822338307344378200092) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 1062963871671484496) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 8560118002699601379364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075)) (node (node (lf 2214797333) (lf 7527136372163099492404) (lf 2214797333) (lf 2214797333)) (node (lf 11806208974138999439392) (lf 792711602964267022) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7852564517) (lf 8781713125362212110384) (lf 7852564517) (lf 7852564517)) (lf 3162439)) (node (node (lf 3154485291) (lf 1130500273425743892) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 9076861015148939018260) (lf 59928820162573) (lf 59928820162573)) (node (lf 1040495) (lf 9076861048134287851600) (lf 1040495) (lf 1040495)) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 139651667968076) (lf 10134610055) (lf 10134610055)) (node (lf 134702322458773) (lf 891809493645049904) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 891820483057057824) (lf 118211661586583) (lf 118211661586583)) (lf 135256306679992)) (node (node (lf 99516071190675) (lf 138550143057966) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056383) (lf 1108015261108060268) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 1153030367264423972) (lf 14832804045) (lf 14832804045)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 9298077853035035983936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 9076536752677232869390) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 8781541992974418231352) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 90673421238059478307651620) (lf 792718756635082774) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 9076536757075279380502) (lf 121509793800333) (lf 121509793800333)) (lf 7449944145) (lf 98966515908636))) (node (node (node (lf 13624254603) (lf 112160387203096) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 1130512370469748792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272537) (lf 1107999865461932064) (lf 6510272537) (lf 6510272537)) (lf 141304224719085)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009373) (lf 882782497342226444) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 8560172046994641551398) (lf 17114587351) (lf 17114587351)) (lf 3162407)) (node (node (lf 12148121765) (lf 1130512367516958732) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575462789254) (lf 1062930883167911956) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 9076689904751377694788) (lf 1908841) (lf 1908841)) (lf 3260777)) (node (node (lf 61026184060943) (lf 107762541953056) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1153022669743390742) (lf 1712209) (lf 1712209)) (lf 16309182643) (lf 1835104)))) (node (node (node (node (lf 1089541) (lf 138550143057966) (lf 1089541) (lf 1089541)) (node (lf 11879702701) (lf 1044925283906158628) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 747687700647411744) (lf 16309215443) (lf 16309215443)) (lf 9298262528114529304756)) (node (node (lf 918828892453707914) (lf 117658213859356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106115288719541) (lf 1130517868967493702) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 6789194542823244169252) (lf 1810635) (lf 1810635)) (lf 17249067261)) (node (node (lf 963853893275631750) (lf 9297942734051098345516) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575599) (lf 8781713105571002810380) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 8560181059691454447664) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1368229) (lf 936833944174329870) (lf 1368229) (lf 1368229)) (node (lf 15638012101) (lf 1153022669609173012) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 9076843028238220197958) (lf 139104127639725) (lf 139104127639725)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 1044926383417786406) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 1062946276330831904) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372058511608756486326)) (node (node (lf 14161436819) (lf 100067101294636) (lf 14161436819) (lf 14161436819)) (node (lf 1515673) (lf 1130538760359821392) (lf 1515673) (lf 1515673)) (node (lf 8389402717) (lf 7674728330355460833316) (lf 8389402717) (lf 8389402717)) (lf 3285391)) (node (node (lf 101715094462613) (lf 9298059832039456702516) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151800) (lf 1071934784021987342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 1153052358302613552) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 11745452171) (lf 1130512368053829652) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 936831191234117654) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 8781713156148537688168) (lf 8523735087) (lf 8523735087)) (lf 100065759117336))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1044931880975925296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1098986069003108384) (lf 135804653068439) (lf 135804653068439)) (lf 1024123)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (node (lf 1400987) (lf 1130537662861443182) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 9002947946860493013028) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 990895282651873428) (lf 7822338331533634011208) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026932878649892996) (lf 1153029266276384782) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986798631) (lf 8560226100085774745656) (lf 7986798631) (lf 7986798631)) (lf 3391835)) (node (node (lf 103915460010125) (lf 1130512368188047382) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 6789194535126662774806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315726385) (lf 116558702215196))) (node (node (node (lf 42333143932939) (lf 7084324427007554584600) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015642742935) (lf 1130533261190987832) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704851481) (lf 1108013059601661984) (lf 5704851481) (lf 5704851481)) (lf 9445872513900345000124)) (node (node (lf 7822230220957885309060) (lf 139650862661696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953559213) (lf 7231862344203410636812) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600452128) (lf 8560181054193896308774) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309863)) (node (node (lf 99517413499013) (lf 1062934733606715404) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 6125057704176870785044) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 9002947964452679057476) (lf 15638257865) (lf 15638257865)) (lf 3375473)) (node (node (lf 131403519221927) (lf 138004682096672) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 1153029266813255702) (lf 6510223433) (lf 6510223433)) (lf 13724936101522781798484) (lf 98967589650476))))) (node (node (node (node (node (lf 90119) (lf 116559775957036) (lf 90119) (lf 90119)) (node (lf 8781505959783715651750) (lf 747687708499165220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 9002902903167637831702) (lf 6510223433) (lf 6510223433)) (lf 16443662549)) (node (node (lf 9887797121271134789636) (lf 7896026202248525037592) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076626847213796245654) (lf 891820488761327684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054145536024) (lf 140753461166112) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 14093884496544902529086)) (node (node (lf 10256632912558071889926) (lf 138552156323916) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16980091061) (lf 8707610877302113878028) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668572) (lf 8707908129171172032550) (lf 140752589668572) (lf 140752589668572)) (lf 3244337)) (node (node (lf 1324114369164197927) (lf 85221680873486) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729796874309) (lf 7674584206371291693076) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 9076870048736472842308) (lf 7449976939) (lf 7449976939)) (lf 3277173))) (node (node (node (lf 4630683653) (lf 123157382692916) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 1130537657895387172) (lf 1466419) (lf 1466419)) (node (lf 5704818709) (lf 936838887815544864) (lf 5704818709) (lf 5704818709)) (lf 13798732086115580952630)) (node (node (lf 9597698182) (lf 7379508363183486566428) (lf 9597698182) (lf 9597698182)) (node (lf 12953526455) (lf 1071965573368102982) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 8707655926492527198244) (lf 2056415) (lf 2056415)) (lf 141304358772929)) (node (node (lf 1253401) (lf 7379517380278345973806) (lf 1253401) (lf 1253401)) (node (lf 1144019871287656622) (lf 6051198666989325418510) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315726437) (lf 1153030368069730352) (lf 7315726437) (lf 7315726437)) (lf 3522881)) (node (node (lf 1515685) (lf 1130538755930636302) (lf 1515685) (lf 1515685)) (node (lf 13758980235) (lf 1153029266679037972) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1153052359779008582) (lf 139104127393965) (lf 139104127393965)) (lf 3359103))) (node (node (node (lf 2617434119) (lf 117661166649416) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 1130537658029604902) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151175) (lf 891813885987192864) (lf 5839151175) (lf 5839151175)) (lf 17249001657)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548467) (lf 1130534363923857512) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 9076680879959936892964) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 221195) (lf 7896107283534492270646) (lf 221195) (lf 221195)) (node (lf 46734412161093) (lf 7231862345302922264590) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 8781532985775163473976) (lf 16443547845) (lf 16443547845)) (lf 3457359)) (node (node (lf 24741897609229) (lf 1130533258775068692) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 6125057705276382412822) (lf 112713566560397) (lf 112713566560397)) (lf 131407344877742) (lf 117657945423896))) (node (node (node (lf 13490135173) (lf 6715317487938654404632) (lf 13490135173) (lf 13490135173)) (node (lf 31339772796951) (lf 1071953478740197424) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108003719927611542) (lf 1071965570347876384) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056427)) (node (node (lf 117108257235077) (lf 138550545711156) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575925) (lf 7231763265011608305676) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 9076861023945032040484) (lf 794719) (lf 794719)) (lf 3522845)) (node (node (lf 53330676293661) (lf 738675560435449868) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504451858438) (lf 1153003977911222292) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257831) (lf 1153052358839484472) (lf 15638257831) (lf 15638257831)) (lf 3408225)) (node (node (lf 8707709976289488486540) (lf 1130534358420930582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436399631) (lf 7305739397988488773654) (lf 5436399631) (lf 5436399631)) (lf 1657385143260282928) (lf 1474612)))) (node (node (node (node (lf 1106053) (lf 100067235512366) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 1130504672546062372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097868) (lf 8707908120375079010326) (lf 15034097868) (lf 15034097868)) (lf 16980549845)) (node (node (lf 95118293049477) (lf 9371909843336049639448) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953558581) (lf 1044942876092203076) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 6789149506826970382372) (lf 761931) (lf 761931)) (lf 141304358953199)) (node (node (lf 10256777044238889312262) (lf 138552693194836) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564735) (lf 8707691942095406694412) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1153022671488221232) (lf 843877) (lf 843877)) (lf 3178809)) (node (node (lf 12282355879) (lf 1130494775464869902) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147973) (lf 7231871355800711905300) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 8781587036667273412678) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309943))) (node (node (node (lf 1351813) (lf 109963377180726) (lf 1351813) (lf 1351813)) (node (lf 16308936883) (lf 1130500274633703462) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 792724797103849504) (lf 134704470319301) (lf 134704470319301)) (lf 17114783975)) (node (node (lf 95667109314694) (lf 9371756723147742019612) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288703129) (lf 140750777180230) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 7231952429390097743908) (lf 1728667) (lf 1728667)) (lf 17248821441)) (node (node (lf 2214797335) (lf 9371846805035894243374) (lf 2214797335) (lf 2214797335)) (node (lf 11806208975238779568160) (lf 9076473702282449567758) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 1153035865627951152) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 1908913) (lf 1130493676355878932) (lf 1908913) (lf 1908913)) (node (lf 42336231399437) (lf 8560226080294565445652) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930401964) (lf 8707908152260916215888) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3473791))) (node (node (node (lf 1237127) (lf 116561923440716) (lf 1237127) (lf 1237127)) (node (lf 134702591025301) (lf 1130504673351368752) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 1071957873766367264) (lf 65426781003847) (lf 65426781003847)) (lf 17248886969)) (node (node (lf 83418980840614172431630340) (lf 112161863598126) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564851) (lf 1130534364192292972) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 8707755005684329529380) (lf 15101305037) (lf 15101305037)) (lf 3260685)) (node (node (lf 1286173) (lf 9298059838636526469184) (lf 1286173) (lf 1286173)) (node (lf 11953940565911115702276) (lf 8707601871202370748430) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892455) (lf 7674737348549831868472) (lf 1892455) (lf 1892455)) (lf 3473751)) (node (node (lf 59926672416781) (lf 140754333892628) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 7305649325995941199894) (lf 114912724033677) (lf 114912724033677)) (lf 7449976937) (lf 1277980))) (node (node (node (lf 1138699) (lf 98966247473176) (lf 1138699) (lf 1138699)) (node (lf 65424767508503) (lf 1130538758212337712) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167561) (lf 1062963868517138464) (lf 5839167561) (lf 5839167561)) (lf 14020088513050675216444)) (node (node (lf 117110136348821) (lf 139650191573046) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 8707538819708075819020) (lf 4094074925) (lf 4094074925)) (node (lf 1040479) (lf 7231952430489609371686) (lf 1040479) (lf 1040479)) (lf 3260709)) (node (node (lf 1315106070263595045) (lf 792718755963994124) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 126458200129735) (lf 891794094777696276) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781959) (lf 8707755023276515573828) (lf 16577781959) (lf 16577781959)) (lf 3342691)) (node (node (lf 26941189349415) (lf 90170355646496) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182422974478) (lf 8781478923887937257494) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16443662547) (lf 1671244)))) (node (node (node (node (lf 1204359) (lf 116559910174766) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 1130512369127571492) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 9076897045045469675542) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 774704907278172292) (lf 109961632350236) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1405154423445291032) (lf 1130538759554515012) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 104576584825608356753915930) (lf 8560036937906308562980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341879) (lf 1153030365653811212) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 9002893910262034235440) (lf 1892581) (lf 1892581)) (lf 3309881)) (node (node (lf 100617059360903) (lf 882790748645785614) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012103) (lf 7674674278363839266836) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 8707908146763358076998) (lf 7315497005) (lf 7315497005)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (node (lf 1089971177462849682) (lf 1130512369261789222) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470204565) (lf 140748628738080) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 12013707411) (lf 9298077833243826683932) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 1130533262801600592) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 9076626836764408348708) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 3825410069) (lf 7822284277342989189172) (lf 3825410069) (lf 3825410069)) (node (lf 141300197695665) (lf 828740400520101902) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 9003074054247129382960) (lf 6778560549) (lf 6778560549)) (lf 3211591)) (node (node (lf 11745468587) (lf 1130504671472320532) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 1153051256911921172) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 1153051260938453072) (lf 8523735087) (lf 8523735087)) (lf 1245208))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (node (lf 6936804533563976614036) (lf 1130512369932877872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 936856480001851424) (lf 135804116164759) (lf 135804116164759)) (lf 140753999036600)) (node (node (lf 117108257235091) (lf 139649654702126) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466539) (lf 1108015258960576620) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 8560226089090658467876) (lf 16980353237) (lf 16980353237)) (lf 3162391)) (node (node (lf 85837127663780156267462668) (lf 9298113881832055013440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 1153011674090078222) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 9002902921859335503928) (lf 7449927751) (lf 7449927751)) (lf 3293529)) (node (node (lf 90673421238059478307651596) (lf 1130500273559961622) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 1153011674626949142) (lf 130305886822541) (lf 130305886822541)) (lf 7449944113) (lf 100066027552796))) (node (node (node (lf 13624270987) (lf 116558433779736) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 936849887965347896) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839069209) (lf 140751447654432) (lf 5839069209) (lf 5839069209)) (lf 141304224653533)) (node (node (lf 7822230220957885309074) (lf 117660629778496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107757) (lf 936825693675978764) (lf 8389107757) (lf 8389107757)) (node (lf 139653010940118) (lf 9076680881059448520742) (lf 139653010940118) (lf 139653010940118)) (lf 3211559)) (node (node (lf 11611185285) (lf 936833944040112140) (lf 11611185285) (lf 11611185285)) (node (lf 126458200121478) (lf 1098959680723746836) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047274569) (lf 1153030369411907652) (lf 7047274569) (lf 7047274569)) (lf 3309929)) (node (node (lf 61026049777679) (lf 138001997414432) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 7305793441184017317910) (lf 5436448841) (lf 5436448841)) (lf 9224480056519836713138) (lf 2064508)))) (node (node (node (node (lf 1409392645) (lf 105565196386356) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783085) (lf 1130531060825522212) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 792723697592205344) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639157) (lf 1044943975603830854) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 7231916400593078714404) (lf 2056413) (lf 2056413)) (lf 141304359002337)) (node (node (lf 963870386017198226) (lf 7822230229749414133804) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114341567) (lf 9076861010750892507148) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 8707755012281399296048) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 1450151) (lf 1044920335231418382) (lf 1450151) (lf 1450151)) (node (lf 15638077641) (lf 7305793440084505690132) (lf 15638077641) (lf 15638077641)) (node (lf 130307900154029) (lf 1153049061244076102) (lf 130307900154029) (lf 130307900154029)) (lf 3441021))) (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (node (lf 33538930286613) (lf 1130531060959739942) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098995421161226388) (lf 1071953475719790624) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249001717)) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 140751448268880) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 8560172045895129923620) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 12416393367) (lf 9371846808334429126708) (lf 12416393367) (lf 12416393367)) (node (lf 1153027620231151792) (lf 1107963581577822222) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 1153055656837546032) (lf 15638241445) (lf 15638241445)) (lf 3342663)) (node (node (lf 15772016811) (lf 936833944576983060) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 1044917583901622294) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 9076861061328427384936) (lf 140203773485231) (lf 140203773485231)) (lf 105563317338136))) (node (node (node (lf 1253511) (lf 139653010145376) (lf 1253511) (lf 1253511)) (node (lf 9002857884217955877012) (lf 1130531061630828592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1107993268392067104) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 86321931657349) (lf 112162266251316) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056363) (lf 1130538762373087342) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 9076734923155465437220) (lf 16980353181) (lf 16980353181)) (lf 3375389)) (node (node (lf 990895282651873420) (lf 9371909869724328706120) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 9076689875064563744782) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 6912794663) (lf 1153035866164822072) (lf 6912794663) (lf 6912794663)) (lf 3473755)) (node (node (lf 130303739076749) (lf 1130517865746268182) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 7305703369191469744150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315529777) (lf 138548935098396))) (node (node (node (lf 42334217805837) (lf 6715398552731947221016) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968320663) (lf 1130534360702631992) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510157849) (lf 140753058463776) (lf 6510157849) (lf 6510157849)) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 112163608428616) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 7305649320498383061004) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 8707755006783841157158) (lf 141302345490641) (lf 141302345490641)) (lf 3326247)) (node (node (lf 125906229502117) (lf 1098963530625744908) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 6493992585651732906004) (lf 5436416071) (lf 5436416071)) (node (lf 1908967) (lf 1153035866970128452) (lf 1908967) (lf 1908967)) (lf 3408241)) (node (node (lf 131404458762415) (lf 135247849324571) (lf 131404458762415) (lf 131404458762415)) (node (lf 663625) (lf 7674737329858134196246) (lf 663625) (lf 663625)) (lf 13724936101522781667380) (lf 100067101294636))))) (node (node (node (node (node (lf 155655) (lf 123156845821996) (lf 155655) (lf 155655)) (node (lf 8781442908838841073806) (lf 1130494776941264932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 1153030366324899862) (lf 123709085556937) (lf 123709085556937)) (lf 16443662517)) (node (node (lf 95118293049483) (lf 8264961083723387158552) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651826838) (lf 1130512371275055172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054011318296) (lf 1108019656671526944) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 14093884496544902398014)) (node (node (lf 10256777027746147745798) (lf 139651667968076) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12684992669) (lf 1153012773467504652) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 9076861025044543668262) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391797)) (node (node (lf 1324114368627269638) (lf 738675560569667598) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7047028805) (lf 8560027921910960783380) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 1153055658179723332) (lf 16040960235) (lf 16040960235)) (lf 3162487))) (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 1130538757407031332) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 1044925280483049504) (lf 7852433429) (lf 7852433429)) (lf 17114783987)) (node (node (lf 95667109314694) (lf 7527082315773431414812) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639129) (lf 1130534361642156102) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 8781442902787499622436) (lf 1826971) (lf 1826971)) (lf 17249050849)) (node (node (lf 31337759301653) (lf 7896026214343152943150) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 6789068429939049660430) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 8560226095687728234544) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 15637880997) (lf 140754333843470) (lf 15637880997) (lf 15637880997)) (node (lf 15772246155) (lf 7674737328758622568468) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598604) (lf 9076897071433748742214) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3383707))) (node (node (node (lf 4764917767) (lf 123158724870216) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 1130538757541249062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 936849882931986464) (lf 7986667591) (lf 7986667591)) (lf 16577798329)) (node (node (lf 46732801155093) (lf 138550008840236) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548459) (lf 1130537662458789992) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1153029267752779812) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 1286299) (lf 9298059833138968330294) (lf 1286299) (lf 1286299)) (node (lf 11953940565911115726917) (lf 7305649321597894688782) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443547813) (lf 9002893914660080746552) (lf 16443547813) (lf 16443547813)) (lf 3490127)) (node (node (lf 26941055082509) (lf 1130534358286712852) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 6493992586751244533782) (lf 130305886871693) (lf 130305886871693)) (lf 139654017663150) (lf 123155503644696))) (node (node (node (lf 1646725) (lf 9297861658262689251352) (lf 1646725) (lf 1646725)) (node (lf 34638441930791) (lf 1130534360165761072) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553853078) (lf 1107994367903711264) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575917) (lf 8559928838321111941132) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1153051257985663012) (lf 8523620447) (lf 8523620447)) (lf 3178789)) (node (node (lf 53330676293657) (lf 1130493675819008012) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023060679) (lf 738671705165398036) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 1153055657374416952) (lf 16577847527) (lf 16577847527)) (lf 3490145)) (node (node (lf 8707709974640019669132) (lf 1130537656955863062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747471) (lf 7674674279463350894614) (lf 7449747471) (lf 7449747471)) (lf 1657385142991847472) (lf 1490998)))) (node (node (node (node (lf 1138821) (lf 105564793733166) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 882795697320525860) (lf 1450033) (lf 1450033)) (node (lf 15034097864) (lf 9076843001849941131286) (lf 15034097864) (lf 15034097864)) (lf 16980549813)) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772813337) (lf 1130531062973005892) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 7231871364596804927524) (lf 778315) (lf 778315)) (lf 141304358887647)) (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592311) (lf 1153022669072302092) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 7305793455477668479024) (lf 942181) (lf 942181)) (lf 3211577)) (node (node (lf 11745419399) (lf 792718756098211854) (lf 11745419399) (lf 11745419399)) (node (lf 13490512069) (lf 9002758786880050085908) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 9002947965552190685254) (lf 1941613) (lf 1941613)) (lf 3342711))) (node (node (node (lf 1613957) (lf 116560447045686) (lf 1613957) (lf 1613957)) (node (lf 12282388627) (lf 1130504672680280102) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 936839987327189024) (lf 117112149942421) (lf 117112149942421)) (lf 17114783959)) (node (node (lf 1204243) (lf 9297978754052024352796) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 140754334302278) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 7305739405685070168100) (lf 2056395) (lf 2056395)) (lf 1157564759124213952)) (node (node (lf 3825410071) (lf 7896026217641687826484) (lf 3825410071) (lf 3825410071)) (node (lf 11806208975238779502624) (lf 738668406630514702) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315693605) (lf 8707908134668730171440) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 1908921) (lf 1130494775867523092) (lf 1908921) (lf 1908921)) (node (lf 59928820162629) (lf 1153035863748902932) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413527748780) (lf 8781695128555888640080) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3506559))) (node (node (node (lf 1368199) (lf 123158993305676) (lf 1368199) (lf 1368199)) (node (lf 134702859460773) (lf 882802294390292528) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 1107986671322202144) (lf 65426780905495) (lf 65426780905495)) (lf 140753999134952)) (node (node (lf 83418980840616371656237060) (lf 116559910174766) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564843) (lf 1130537662727225452) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 9002902910864219226148) (lf 16980386013) (lf 16980386013)) (lf 3244303)) (node (node (lf 18143888187405) (lf 9371846814931498893376) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 8781388847497343172622) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 8560181064089500958776) (lf 7986815079) (lf 7986815079)) (lf 3178841)) (node (node (lf 59926403915789) (lf 1130493676490096662) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 7674584207470803320854) (lf 130306155323533) (lf 130306155323533)) (lf 7449976913) (lf 94568469331996))) (node (node (node (lf 1006739467) (lf 105563317338136) (lf 1006739467) (lf 1006739467)) (node (lf 65424633258023) (lf 140754334122032) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839167513) (lf 1071971067906097184) (lf 5839167513) (lf 5839167513)) (lf 14020088513050138345532)) (node (node (lf 117110136283269) (lf 109964048269376) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 738667307118886924) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 1153022670817132582) (lf 15101321431) (lf 15101321431)) (lf 3309861)) (node (node (lf 1315106069726666756) (lf 882790748511567884) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 117661167575174) (lf 936830091722489876) (lf 117661167575174) (lf 117661167575174)) (node (lf 16577781927) (lf 8781541999571487998020) (lf 16577781927) (lf 16577781927)) (lf 3178857)) (node (node (lf 26941189316623) (lf 137999715434528) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879407054862) (lf 9002839852772854530070) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443662515) (lf 1736788)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (node (lf 4362477613) (lf 936838892849070116) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 1153055655092715542) (lf 16309199059) (lf 16309199059)) (lf 139104664461493)) (node (node (lf 918820095354028164) (lf 112160655638556) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1405158271937331224) (lf 140754334285892) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827037) (lf 8781397866791225835556) (lf 1827037) (lf 1827037)) (lf 9445881521099197104318)) (node (node (lf 118209782161559) (lf 139653010145376) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341871) (lf 8707908114877520871436) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 1153029268558086192) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 127005875364007) (lf 891797947900542990) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 8560117993903508357140) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 8781695123058330501190) (lf 68726792233005) (lf 68726792233005)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 936839992360697894) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 936845484885409824) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577650871)) (node (node (lf 14161191059) (lf 9298113862040845713436) (lf 14161191059) (lf 14161191059)) (node (lf 1581241) (lf 1071971070926241872) (lf 1581241) (lf 1581241)) (node (lf 6510321749) (lf 1153022670682914852) (lf 6510321749) (lf 6510321749)) (lf 3219847)) (node (node (lf 3825475609) (lf 7822320306140008218676) (lf 3825475609) (lf 3825475609)) (node (lf 869299194305118384) (lf 891790796242812942) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 9076861030542101807152) (lf 15906709733) (lf 15906709733)) (lf 3227975)) (node (node (lf 11611234443) (lf 882790749048438804) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 828744798566613014) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 1153052360450097232) (lf 909359) (lf 909359)) (lf 94568200896536))) (node (node (node (lf 13355835527) (lf 138552693194836) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 936845489918836784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1044942872669356064) (lf 135804653068487) (lf 135804653068487)) (lf 140753864818872)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466523) (lf 1130538762238869612) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 8707800041680603316260) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 846763051944411276) (lf 9298167925027583557696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289221) (lf 1153012773601722382) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 9076689898154307928120) (lf 7449927719) (lf 7449927719)) (lf 3342681)) (node (node (lf 130303739125925) (lf 1130504671606538262) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 7231871356900223533078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449747505) (lf 105563585773596))) (node (node (node (lf 7453250302387237781643) (lf 138548666662936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 1130517868027969592) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256201) (lf 1062977062656868384) (lf 6510256201) (lf 6510256201)) (lf 9445872513900345131228)) (node (node (lf 7822230218758660702340) (lf 123158187999296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107741) (lf 1062926485121400844) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1153029267886997542) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 15369347237) (lf 1044920335097200652) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1107966880112705556) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 8560226106682844512324) (lf 7047258185) (lf 7047258185)) (lf 3342697)) (node (node (lf 131403519221931) (lf 138004279394336) (lf 131403519221931) (lf 131403519221931)) (node (lf 6510223437) (lf 8560172038198548529174) (lf 6510223437) (lf 6510223437)) (lf 2007157) (lf 2080894)))) (node (node (node (node (lf 2483134469) (lf 109963242962996) (lf 2483134469) (lf 2483134469)) (node (lf 12953460911) (lf 1062939682415673380) (lf 12953460911) (lf 12953460911)) (node (lf 1089988771796639890) (lf 828752495148040224) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 69826975031351)) (node (node (lf 1171471) (lf 139648446742556) (lf 1171471) (lf 1171471)) (node (lf 101717107974297) (lf 1130531063107223622) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 7305703376888051138596) (lf 1810587) (lf 1810587)) (lf 141304359002305)) (node (node (lf 7896026202252887867526) (lf 7084369473998944649260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 1153051256375050252) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 8781541988576371720240) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 1515687) (lf 1130531059349127182) (lf 1515687) (lf 1515687)) (node (lf 1044949476249747652) (lf 7674728321559367811092) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590605) (lf 8781713137456840015942) (lf 139104127590605) (lf 139104127590605)) (lf 3473789))) (node (node (node (lf 1543626759) (lf 139650862661696) (lf 1543626759) (lf 1543626759)) (node (lf 31339638464533) (lf 1130533259983028262) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1107982273275625504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896681)) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 140754334384208) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 8707745998485074772004) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 12416393365) (lf 9371900851529957670964) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620231119024) (lf 6125057700878335901710) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 7305793459875714990136) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 15771984011) (lf 1130517865612050452) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 1071939182068498454) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 9076870070726705397868) (lf 140203773452463) (lf 140203773452463)) (lf 109961363914776))) (node (node (node (lf 13490135175) (lf 139654889193596) (lf 13490135175) (lf 13490135175)) (node (lf 9002857885867424645268) (lf 1062946276330831899) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 140750642249760) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072827)) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056347) (lf 140754334629998) (lf 2056347) (lf 2056347)) (node (lf 9298167940976408625308) (lf 1153035864822644772) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3391773)) (node (node (lf 8117414155484147122316) (lf 138004682096667) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839556) (lf 8707908115977032499214) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040927463) (lf 8707908139066776682552) (lf 16040927463) (lf 16040927463)) (lf 3490139)) (node (node (lf 6936768500368374268044) (lf 1130531059885998102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 9076590800270807924758) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7047094321) (lf 139648446742556))) (node (node (node (lf 9887652997285959254020) (lf 7084333434206809341976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7010591510958326464662) (lf 1130537659237564472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054145634376) (lf 1108015258624950304) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 9335178535360133824700)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980123837) (lf 7674584201973245181964) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474257) (lf 8781541983078813581350) (lf 141302345474257) (lf 141302345474257)) (lf 3375405)) (node (node (lf 1026919682631049348) (lf 140747891376140) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874311) (lf 6789140490831622602772) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 8707908145663846449220) (lf 15638241481) (lf 15638241481)) (lf 3457393)) (node (node (lf 131403519221903) (lf 135248185573408) (lf 131403519221903) (lf 131403519221903)) (node (lf 794705) (lf 8560181045397803286550) (lf 794705) (lf 794705)) (lf 13724904574675183108148) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p25110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ec28f85ca9e6b3af43b74f3384ee3372798c1f1030d3cbe29884230695119e1c78ec288cb119425084669e5b016c7244f2b882a118a2f5c5eb0a8a1482794c42506953c8e7908f2302153c9e0958c249e4b09c478c410786ca041c791cf150e713c862ac844f06c93c7e2b6828780a20dca142c285059a0a1a78ec0291dd51e2601f81068d9f1e243674f1b801a046a78cc553008a0622093c0b1024e09a40c4810b1e2f1be478ac7790dad097e02b837084b7097c162825a9e27132c788c4ef0a052da607084d7087504862038f0c823b048400a811c886318c42184b639e222da40978b629e2304d40948bb69e1f02cc0784f0d8996140a2d7c017011237822d6c5af0a2e16b2785c79f0e071e043814f0982b202cc6f04f078aa215e2782ccdf0c7a336a781c63d19bd3c0631e843a964f04dc5934eff8a9205fa77ec27d04ee06c277dc1cf12393be621784b29def19742d98e969deb0c7c13f4ef38166046a773c54107aa16ba5cac13702662e52380cee70e013bc600f81cf02dd3bbe05980f69ddb03b412c4eeb80e20262774cd291a5617346934ee78f361ea276fc0d91dbd3b962b781989dc71ab42844ee1899613341af450b856e0cfa284c50b092e142238cc7b10e170b04393871884e709cc3d587910e153b7e26b83309107109c441415d828e057276ec2b7066d3b6e0a58147012d105e20b85f48f071e543c14ed980e2029276bc68d0b813b560db80189da709ac0c44ed186360cda767c1eb0b893b3602483648f0b1de43c24ecb84520b82764c03901e53b1e2b585208e0b1e243824ec58b921dba53fc0170149272653f823f13911d263ce87910e91375e32d8dd69d8700bc1ae4ec18a42198c2f884b29d7f0c441954ebd8f261cca335c65b0cd53aee026806a9d73080c2e246698cb619a275bc65b05e219aa757c6631d5d3ad6294838506913ace36586ea9d6317140da82e09d5f17b42594ead847e14ac01181709d5714a41c385789d53011413481871d4f0a54752c6f30f261c32751c6190cf5027605980f28137026c007809c9d43134c1a783d89cf30c4473c4e9f85ea165c3374e9d89f60cbc74dc7670ed21c8a33ec661063a13c435286950ace0bfc267867d01f7161c07d4e9589e23a5274cc65f09aa183433f4e97898a16446eb4e958cc21a94749c31d0d2d0d0626c867c81f7197c33d867d0bd614fc29040f581ea004407d433f86820b0c19f4e9180720d6235bc017002a029235ac00b0d6e1ad21e0c07307820262744c0591d113a3e33086270d2a12842fa4e8d89f61a24745cdd50ec5381e10e8e069cab000472a4e8988ba38e2743c3230d311aee295816e88630c84349442d885a10c425946b38e1a1c4c35986bb0f0e1dcc742c6230a1e15e272bc0011cad3a0e26983dc9d0318543294e7f8ac60dca73ec229050139ee01c80f69cf30bac1974e778dd21c3a73ac017023539ce3c9876e9ce31aec3a984828da3001c00086d1052939be059811e8d33198434c4e6d8ef21c4a735c48509ee1032368c0cd0da21c3a734c4210905399e2a083d106bd399673085788da31e543684e6388a612ca4d0c9a3134212ca730c6e90ee1397e2a4803b06b51cbe3b0872e8dd31e543744e5d8722396e2b183709cb302cc378c03704a603da35fc6bf0de101de0a580769caf14a42bc8e25069539562418e290695394e3bc87529ca301d40524e4f8ae20812726c1750031392e2c385c09c9315c41b84e4781660462722c5cd1a3d390e20385028dc713443714e41860e056a71fc0eb01b2006271ec0d501ca00620adc4d702b538ee26984389c7315b41ba474b8e9613ea71bc57106e938be0a38e2e9c6b15c40cc46cb8f121b2a716c1471c591d0e3d387428da71de43694e338cbe19f2718c7950e551d1636f87648d871b0c3a2474b8f321d92360c6c10e9538860a38e209c5f136c716c2fd02b938ae39787610ddd38a639587950ea1372626d8dc89c43137471046938cc21a4a713c0010a520d242bc8e258e561e543b84e2382960292710c30b02b9387e2c385a89c0b087c70245e58f4a179270ec7090f221e7270dc5670b8138660da82049c2f06d42d1817703c1385628e851f0b81384e28a85170b81384636287a09c1f01e42c78e009c1b16cc70485e78bce1e963d287a70ef503be077835708811dfe361877e9bdb0bcc6f64e0b9baa1e5a704c65d09da16cc3414e0785f60cda702c2b5066d374e1568dd29c07023c0ae4e01836a07926e7c65d0b66373a6ffc3a5096537f632f83090b4a19fa6efc65b1bbd37ee38f86df8f361b7a6fccde5065537de18081b5043605cc6fa83cf03c137d60b9830103bd1c1e3cd87069be702440bd81e69be302fc2fb843a9bdf164c0ea4ded8992164c3374deb845237a60da830105c1379e0a184c902a137963cc871e9bc70c0c06f83309bc305740ac830301ed377e264866c9bbb15141ae4ddb8dce17263c986f28b8f171c28d85c8815302a400980aa8e4b1ec419586c78d8e1c926ecc4150875375e2f2866f0efa1e663cd87989bab1e9c3d24dd385f20cda6e8c30103c1373e18984ed0d1237361978dcb8f4a1e9c38e4dc9828e024c371c30702b91b1636286e286670ffc27284fa82b7051c070815a8663051c0ad42bd86660af41984dc7828612f4174816502a1371610a85b70bcd) (q (ReplayFast.packedGroup 6 0xa5438d82370db61db40858b85015e00ac07b842109061d4c3aa87790ec21dcc3c68e849ccf33740938fb9194137ae7b584829bc300947e14cd780a2285e2b483708e67153c7628f2484eb161c2d34127824e3e243998bcf0882049c0928a17005602cc13a85230a4e14942948cdb19ae32ec21a80f306be399c1ea8de084eb1ccc5e780b3009a1104664838104ea049c0928a198aa23d9c7398f068e671104664838104ea049c09787331ede286465843d38a820f4a399c5511e0e1dbc3c986f30e663e7c0c4474f863e37aa13acc93024e1d3c5c28f45009e04947c28275179d3d160938f339f0632c2612c23701ed1d3e7c381268e271c6c37e427d83d61a042dd85c719b1049e0938441199215441c0827d027e04e46588bcf08920d9439d87610df61c4c7df8c928e27049c13e8c25199204e45e7844908820e042a8836519be1cec3b08775027e32c40ce8ca108820e041948faf1f8a336c31e8cdc84fb09f42208cc907021544389874f179e11241b287390ef21b5c0868f4519bd1d3e389844119920e04093802b0aa201340598f3306ca1ccc3c9874f0906108407b82a11c8d1cde24c845e8e2709f42208cc9070215446588713179e112439b8fbe8e273324220838104fa049c0158551142e0134059871319423d9c3c9876f1d563ebc79c8cbb19b6335c7e084351cce378404e4f678de61ccc73dce7b03111c4e09380b3009a32c46648441070209f47b98cdd0aa21c4c7da4e7b86ca0984221811e84fb324c0cf827c84eb09d4723427d9992049c658827d179e11042a8838108920d9439d87610eea3c1c7b38fb519b909f666480b304fa1cec3b087751cf606746504e7b88820e042a88eab1e0e3ebc79c85d51976148c66d8cd719b210d42c38e7b0c0e3b1a13ec04f08820e042a883651e96110c66e827d023d3d4e1d283dc8e271dbc3b987930ef21ccc38983650886047c1308f529e07053c04041279992049c5c28f0319ba3dd63228cde9e0711041c084471e961ccc3c9874f0906109c7db456f89e63a1a093ccc90ade324c093844119620e047b98cdd170a01a47818cdb04b6090c40f456f999211042a88b85070232c47128cbb024e30940ce806919420ca47bd8fad08820e042238f4b0e761ccc3b087930eea1d3c7348f74824f32c45c284410aa215bc6498f9b179e11240934f9b88820e04658856f19263dcc66e8f9b0f261dbc7d78f049f3711042a886f30e663e6a791c443023915be5c28cb11e4633742b7819d1f563282712c0251d5638947e14f2388820e042238f4b0e761ccc3b087930eea1d3c241842519763f2c5e780b11e453f2e2108c25005e11042a88a171eea3ce457f8cd7029e399c78487b29d1b139c7464fc99da63b1676285789f8f003c0534fc58aa209b422786b3052d3dee6128b85142e2bfc0a78f7a8b5f136c2d74fc38a523ca27e0cee70ce6337a50cc52719ba190466d46d19432285c21086d1048610b466d4ef98172107a773c1d91dcd02de05b84b2886710cc77c4fb588823ed42bc4fbb8a9e3eea7dfc5531eed3dd601a84410aa23c1c79c85231eea335a7dec55303121bf438d8fbb8eee1e3c7424fb98ae23eaa7dbccdb0c96337a7d6cfad19b93ed62938f049f67175466c4fb18aa63d427d7c5271e0d3eb62b78fab8882176c2ea8cd719be336476bc5871dad3ea67128f069f4f1e2c3bc86f903111db605881290215144e37e85130e361db27d2c37706e13e8e02c845d06e53d8e02281269e93134c21d4ea59d4a0a5a66ac5631eb111067a48cd50ac611041bb8f5980a20dc238ac7610e293d2666a8f591992335465881a1192601242ae8f4919ba111c1358ed30dfa1c6c3c78f629e933d2466a4f9184d63a9c7694717802e02b2160c7a70e2e0b02220cf9100a211027d0c5810a4107de0fb82e09f3f03fc1b24f9d812603ca7cdc3651eaa110c130811c9f3314dc7b045c58a3e1712791c44f04da3c8a7cbc2691ea93e562ae82691eaa1bf438d873d1f2711241b24f9199aa11047c7c563072a0dc27b4c6231ed21bf27a6c6370509110666a8f591e9910f621e849908813d367a68cc89ee701247b94f4d996206846498f4d0aba0124223826b1e961cec3b0878d1ec7188c2f48f629f1b1de436b810c9f1718dc2324f89970a3e1e0998c249f0b04b46124f338886111c799811e9f0704dc61247379e7e0d92367c6cf0e6d3e0626b81589eff145c2e24f7d8952128c22f4f7b8fb220dc17e81568dab1e4c36a4f798a1a3dde13481889eeb0f541af43d3806a0f4a7b3c50f0a1a113c790826d0e763d9c3114f739e963cfc7694f5b84d609a47ad8cdc9ee31cac21287950ea2121a73ace7501493dbe1388f211eaa3cfe79f873a87a70f541ad43c587a60f142594f6d8c4e14827b5c44306e93da638d878e9ecf1d843c647878f261e1a7b2c00302153d8e66d864919bd3b4e2ad8ed29ec3161c2d54f5f8b0e17127aec13b1cdd3d4e7a982969eb711745e74f598c9a337a312c1bd05c1188631285110c413d5e2ad827103113d562ae81889ea70ca46124f5183de061a7a7c1eb01593d367a48cdc9e97156422383649e93190c66f4f4783fe02a27a2c2710c8a33727a1cea71e313d0612680f6820b04ac13481051e2e062279fc7610df53cf625183d69e7707641ea80989e7314942bc4f378ace) (ReplayFast.packedGroup 6 0x1ca42e486b1031202bc5b3c261023d2bee21e8cc3084e1f0a3e3c7c71de62ba65748b67026e2dfa574c1350266307a3e3c11b015e02cc05c8afb0f8e2dec5748b87008201bc0108dec8f8f2bec21287c30872132c26987c70f8213e46f54afb98422bec5c0814f09f21ecc5a787c69bc306846f04f2781b602f278cc5270af133660108cd89e2f0f940554f098a620d2a782c02f1de314ec1ad4c9187ca3242762c5530aba332a6f0cde116953a8e17e833097a7111c5e94cb199621faa74fccad16fe1b6c6594afd87ca2bf26f6cded19b13a5e21c84a907b13a4e25185029d0b11242258cd09ce70f945e64bc984d220b25e2cbd117922f2c5e98bc50a5201043c94e6986b60d642a2843a9cab085c6e74e49979a332c6578c91199e00fc13485270e2938d627c8c229c4b10d46ee4e1780a20dba703c0511cfd380e1f28cca9bfb0e9403b4a13942628542594def809a046a5a0c5df168137b635887289bd70ec45774de18bbe06745a04ddf87ca32ba66fc0411f6133762ef85d719c5336e79f872a99b30ec475a4cc987ca308a65dc54106b5211e27c88371942211a658c3fd01553286356833e9927157c7254bcf8d4214225c2c5d919992d3e268815896930f941f18b4e95ff128421d47a78e7a1c4c0c343738ae20dca13ec04904f907a601f81e8820f011c08341058aa604123cdc1471e111e5632d8e968f27154c7e4479180923e523c5c2f51bdd1e061c08fae8ef301147bc477780923e5a3b4c65b1d3d1d9e32f8ea28cfb19f474a40ef89a603ba0a8c14302a11d8626d8e028ce3196c33841538286054a0aac14302a91a1632e86848d17197434546878cba1a1a341c65d0d051d7e10d8e168ebb196c6f6466d8cb619b2337c65b0cdd1a2632e86888e4f0e1c6f046e58e4e1b923aac7690ea91d6e3b487668e8f1da43a347418ed21d0235ec7610d791cee3b0873a8e7f1e0439f47098f221c2235cc79b0d711d5e3d387568eb31de43c546c98f2a1b22358c7930d6112563ae84948eaf1d6424a47558ebe125235cc75b0929002e35c800a8d631ac400546bd8d7a002a3a9c51f0b511d460a38f808e5701247aa44178cc6105a38dc52f1de10d0632f83408dfb0c6c70346f38cc23a4a371c1470dc502f60a480bc8beb198c2fa46918cc21a4234ac6610d291a5e330869682af051c0ab4159828e05620afc14702bd1636332858c8cf7197c33d46798cbe19e233bc65f0ced19fe32f867e8da30bdc6ef44878ada3e8a22cc05b1c69110626c8dfc84fb0e047aa87150dfa148c38d835d0eae108424341f98086012459f418b879a0d6a093c2d5059e0a02081c41508bd02ae0c58cc9024e012464981030882010c5a4804d03f202aa0c5c18b04fa067c799427d888209f41c78cbb06ee324c2a9818b024a040c0268e251d562e143b8876f0f2a1e4c39586f308b232c43bb8001030e07ac0d58ca103de2d2457f80a688b33e0c0c5427d8316040c02683710ad233647c184591961062e0c58103009a39240c58103009a0dc42b4827d1962336422cc44103561754650427d8206062c02684411926154c3a887531926062c081804d06de3d6c220827d020604e45c2818b009a0dbc08883710a2a1164017846706b600641d286d08ea7324c0c58103009a0dbc7ad844106e214542218e8919ba154c7698fbd0dfa1bcc1c3871b0f2632ec3ab878f0e1a119c3118621052e10842f48681064e120466d8cdf09ee1aca3a8c06b005e00ac65d8b850db70e1c712427d99760e1c13e46b38c1a1aba0c5c1030316324c0cf8cb10ea204e4059802b0ae21b6c220838f197614a41bb804d1d120dd466e84430a9e15e43598773052a1de411b87531cd203da3a8c18b192615c4220838f19760ddc081804d170a10946f0872b0f2a1d446f5418b8882154c36d838f197614a41bb810304fa3a2466e818b005602cc5e7875508863954210842301ee336c11b824d19621acc14a4bcf888229fe29487148eef040c059802b088214a4739475582060134779418b8882154c1c78cbb06ee062a38ac5531d8a062236dc441071e32ec1bb8103009a09840348e8919ba153c7128e4717091b6612582e084fb11042a981030272062e7128b8482072f3c13e8cb11e4e062c0278bcf0db2011c664857106e2110413e8cb103162f3c36c803f1692011c6648571009e0ddc1c78cbb0a52040c66f837508863954210842508462e1466d802b00d218f466e854f0d660a5411b8a7f01ed040e2208bcf0db2011c664838f197614a413e8cb106ee09b40818cdd1caa108c78246d984fa062c02781270eaa15c47d241e98652043414b87150db1078e0f182c703d11b5e05f814084fb067c0c541f983f208047d98ca083172f3c7c28e85179e324c02284410aa61ddc66e844b021a1b5c36d87790e361be43c7818b04fa1882742cbcf192609c466e87779eea1dda57fc02b088214a400b807115fe0084739c34b1e5e10847a08cda9ccf01441ba476d808a1db478b8f188f1b15b41b84777979e324c0228127088232c43aa826906ee3c6437c87790dae04bc3c6810c8eab2f3c0938441196204bc3aa8c930aa609a478c86fd0e361d5c3bb8eab0af232ec291838f08ce1084241878d8886112c78f8cdc8eab06743aa8f2d024d1d56034844119622f3c0978e670a9e112c13686b31f76))) (q (q (ReplayFast.packedGroup 6 0x39746d040af835a36f45698d83070e2b5c5698d83034633940d68dbd18362c7400f852b035635840578bc5005636cc5d98ead0dde1cbc1a48c1f8756102a56bcad31b060ddc03380ae95a7068c67281ad1b7a14ac60f81ab1ac20674683804b15a60ddc034838f1b422f3402487150ede09a45c48c13002e2862569c02f034633940d68dbd18362c7400f852b035635840ce8d07009601ac5698bb31c4a04e46e08c13048201140b88ddb1f7d2b4e0d58d61035a36f4025819d1a0e00bc03581250346339460f8ad715a608fc75686ed0dd239b43b88295179a09a41c48381182636cc6d0840b081e0dbc1e483bd09de398a057c0af184706b46de4c1f8aa6032e0ce8d06815f307c60d8b1d0042309409280af18462ecc39384250e5a1b4c065814f18fd308e612813f1ac206746118d06984b012c03581ad033a36f46838c1b183e154c58e8017179a1dc43b78e31171233646d083931b65307e60d8b1d033a341c2a98c1f1b66336471887711799307e60d8b1d033a06ac0d18ce5003e14ac6838d61009630941c980691b42012460f81011432304a612c52b0aa601ac6118bb31cca3ab2611c139182601141348a7e97930a145e44c2181be0c0c26d8330983f14a435e4c1b80963b625e9c6db17652f360d18ce50a5615e25e2c02d005600a46728bb3163a336439885df0d7e34dc75681ab1ac12d9e0338db31b062d842ef8d37008214a42a981ab1ac229fc36d857904d22ecc3b88c13027238c437480b3034633941f0c027069605c42108c2487b70f6c24d83e08d6317245c4872b002e2d9a080c55d0092172475e8b890e560d9403681010d612e262ae8049170f17247a78186970b11245e94b83825e0a5a5a9c0471f251f1e301852081031f1c0408de101552d462ef85d3194d2d361148254882f08c420b4b4b837a14825a4c0bd00312d1e22586228f8f3c5c3e34b45886a0d7a5a0c51b0b4d2cfe2ef80aa965f190c28447c7968a2cbc0558cb116822cfc66587c718460ca4657864d19a51f1e3e387f2968b02ac2ef8b2e96873a145e64b419c6a13e41ca8c26965f2cbc0404b3f8102013c71b4b2f809e067471b8c9e9653185421b4b258abe3d7a57ec43701ed1e26058878895d30ebc75a48859c2a18ea3e3cee30fd11e060228fbe8e673dc439346b58ad20dd2050c27108961db2040ccb10b0632c4055808101411a3605a828883f3132c21c4081810206c465880ab03f21a340308377071e1ad459f8b450a521ccc5a9864516a91ad63e385df193a14a43998ca90c8a32aa0fcc081196202ac0d881f90d1b2d042ef83e5193d07e6030806900ce0ddc1c781f916522cfc5a285530a521b6c59280b31eba098414e871501ee108472b41f98f8e177c64e8553008214a475586db0e2a1dbc13085c919be2f1c7ae8b7c810332c4055808101432d2c1f28ccb169601845c34081810206ac658837701422cfc5a180450aa63efc13486fb0e761c541bb8529168a0e3c7c98b468143020465880ab0142324403087c6818304bc13681f8814306ac05080c1035632b4294806106ee1ccc65a83e51c7232ba060c553007e01a41bb8fbf04d217243b780fd025e3aac0608285198a07e62258884818315e42938529198618f466340a1835601a41bb838f1bbe03f413483e51c9204bc66987bb0c7a0a12040c1ab196202ac0408b29167e2d2c5a180a1168e07e40d58b4301422d1c2a983771ee62d4c06086b50ede17240c381eb16923cdc3468b548d6b3dcc5a9878116a218f45aa40c184c21c545a485250ace2d342c386310b8102862a9806100d2019c1bb838f168a1b6c7558b250ee602cc736811f04c229fc72b842101ee2cbc11b81370529020665880ab010239cc0d5806106ee0e3c71c8bc4810332c4030806906ee02ac06080811c0602ac6488ec5008202ac050811f04c22ba40c440a1808202ac05780b315d2061c02080ab07ca32e45c18529004a15e43b880a10d692ba62e4876f07ca32e43c9c5290af102060608081196202ac70180ab19220184034837701561e4c1308ae9023d1e4e02087150f26149c1f28ccf1dce19cc6694ae980ce005c79d80ab07ca2e123c9c0410e2a14941f28ccc818302040d58cb100c201a41bb838f018232346598cad008214a43c980b3023e098438a47939966154c74f40c181561e4c0608137184d03060608137183503060208135018229fc130811f01662ba2060c0c117020984737479381561e4c5c34afb899a0f5a3c9c7930f8f0f9c1ba8569192d1e4e2a980410f8e14a453f86db0f26098408f80b31d122e223e3c0410f8d030638a80c10a4e330a3e3c7c71986149c38a8261023e02cc57d8b808f8f03041358e891989030638a85230a4a32fc0ec85d31982331c2c386730b5102060d58cb100c201a405587c71c06377c0408afd018232425bdcebd0d7b1dbc78340c180de010476283e5197200845bd408186ee01a4701806100ce020409b8cc881032bf464880411d8a0f9404080b3023e098438a81890a4e1be46678e6d086a309414a408180de010476283e517060074040826104d6047c66880af0d7a1dd42bc852719a618f46674081803a3b14020806f03121bd437c86c90d6a39b414a80c107f202023e3c1ab1962018403480ab071e1f1a5c3c3e706ea15a46714b7f9c621dc47554b7b99b2) (ReplayFast.packedGroup 6 0x9c1bd80cf02e104a624b8462820f039c6ec4101822202f2067c6e90ee23c1a058c4a10a0502be01385351e5208fc39886bf02e1002e0578d37020236840948ce50016006c017802b0052360c5d98b1d06f210940e382648017002c0808da10252041c6de8ce5009a02bc69b80b106ee0df41bc806b1b66360c09c853b06ba2ecc63f818b163a078c3a881c70197053c3e740b1801604046d08129020e36f4672804d015e34dc058850d0a4614d42998d831b820e6c1868e2500d606841ae8bb3024a341c210802318fe0124065816b0dce1bb42e486d31ea2033c5b0814f171201c458e40cb838e2c740c58db307ca3b645b040b1820e36f467280b10f4e07a46c180b3004e2ecc79487310d7e05c411f80ca8163041c6de8ce5015e34dc11b83db024a04e409e8bb31ac231fc0118329016205c21edc04d00d606841ce839b1a0e36cc6c180490aba0f940138b6102e20f6c37341e9809a1e2437a87350f4e360c01386d70e621afc0b881e90342341c024855d1cf507a609c813d03d11e9e1cd830d103d1e260268e310dd21b5c6c1839b061a01ac0b8813900462eca36bc027069610842128bb3027203da186c04d073601ac0d7813903d3358411f8bb2820f339402680af1a6e15441c0852b03d20c346b085790ee238c43748ead176604e4059806b07c2360c1cc80191b66041c11b824101ee10d46e0410782da071c58e8071020d07a60578d37003600bc01580291b062ecc58e8425038e07a2186c13d0a560134035819f1a0e01241c08551009a0c3450c8d8301662f4a094c1011b42002c0d48dbd025206946b041298252066c6834129805a0e04026804902522ecc09c80b300d6286418685291b0504a6016855105160e040578d37017e1b6c6c18549061a0d7463f8329025236cc0c58b1d0ea2053c3ec430d815e0c3469b43db9d7a1ac42218364861b0e6418641e9870e0992094c389108d040600580af1a6e04a402680af1a6e00fc0808dbc820b08fc75680b19cee0a6201fc04d1cb5002e0578d371826002c58e80290dae2d8401f80b11b4201440828dbd072a068473f806b1a0e110c09281af03de358413481831f1a1be2082c0b11b420144082854d06e202c46d080af07b634da082c0b11b42014436b81e908862b5c22181051c2d07a60588da100a2304c36b8b61007e002c58e8029015e34dc3d38d0703de061c37c8f15020a01ac0928789024a02bc69b813f1ac231fc13481e8820b0ddc08247a78162368460987a7071e360c29483931b660ddc0cf819b1d56358467287710ee604bc0138e311ca612141fb83488f4f02c47968da08163304c36b8b61007e002c58e84490f7602c468381a11b7a066c2a8838119ca0d942958b7a8163112401f8029015e34dc0f7855d0f4e36f4058873d0e263d423c4c789176502c6224836501620de46d98d830a76062a3d3c55d07021e9c1b247bb86ee304c2248b61007e1eec6de855106ca1cec3ba81071b660e647558d828f772d841ce8bc48daf002c60d8b1c8203175461140b188920df41b2400b982602bc69b800b16c2040405881a5033606a46b08d071b7a01147df82690df239b45c1832918fd02c60258079015e34dc67281e3003e071c4008ad31b0600bc03580b105763582058c125005e33940578d370162389463f8dc10652090414c8e7702d502c61458ce5176602c411f87fb02d6096c37685450da60d7421080cc8d7700b40f142658a6a05bc715834a82530e541c9830d1b7904060058b6100d20ddc0258c13015e34dc0948d0704ca35840d281af19ca36f400f81c70d761b9c0808da107b70e4c186c5df1b650996145812f04d20a143dd412980f202bc69b819f0336358467281e3025e071c3db400b801601a40058c130252368423284490f8a04b463f412980f20e3c1c98d831b660f6c1d887ec801702bc69b80791826002c0e5846500a201ac016802b19ca078c5d981c702521eda0e5c7eb0f6a11d43f840cb835e3582005c0af1a6e01e40058bb3005604fc63f8d6106521fac3f480cb03870bec19b82cf03c9032e0578d37182631fc19487e9019633945688ad50fc2072c0e182651ba63bfc0d48d83070e36f2132c30d06360c6418e87e30fce1fdc0f982650e321a12065c07902d2071c0f187e0801702bc69b806f182600fc058801d0dae31fc0a781a519ca071c03f86cb001502be05780ca96cf2d4c2248e710e7104161c7839316cd02be0578105176606b40d581a31b7a358467285531d5a39845e64c8d8aa6309e756852b1cc902be1bb80af16c201040828bb3035a36f41c085531b4201440d581a31ac2339475686e70b92061c0fa8c23942e36fa083c3e516c1041601580af16c20414609804d027202cc0838da1008601ac1bb81ad033a068c6de8d0719ca14ac50c4bc587ca36ca083c04d015e01ac1bb838f072a0e4c0ce8dbd16ce341a082cc7f184604146d0844901fa11945e28db3025a0e042a88b53020e1cd439c80031c62394c47f83991b0614a41a483ab1cd504165e28db3015e2d8401f802b072606b40ce81ab034636f46838d6119ca3efc13481050a561bd400187150dd20e1c0b88d83048238946e04bc5978a36f40578b6107ca3684612c0511f1d2f161c4812d01fa1ed409f8d61033a01a45e48d0695af38dc6834ad3870e36f41c183791b66)) (q (ReplayFast.packedGroup 6 0x26527ffc14b02923fee01680189d37388c51b897500360b6c0a482c905a2052c101899b03de006401681df1d3602aa76bc6030cf53ace0ef85ac9d37071c3fc4e4f9d360cca530ca611c9b085410987fe94c31fe410b880e94973acc04146178542096201bc0370c2d29060ef814b02923932056c2db05a2052c0568a2b9c9e097a4d8c5671dad263e01c8f0e92fb05240a3803701e524762a88eaa803725fc00d8a5b01961fac1c3891d12f925fe0a4814b00ce00624bec377070e0e245278a5712f715044b1496d8a3616aa4b2c54f0af1258e1e5835a803705240a5801b0031189e31390010be909761f4898e803700bc527801b019614dc16d82c904ba161c016802b03be28244d885ab0a6a10941d5834d0e621afc0d7830d149509760178a4f093e12b401589b1087210940d08a6505b60b445158205200a263c0fa881481973ff4065825d123b00bc527425d819625b45308ffd04ba073c0168a0884bb127c258834307be032c4b68a6105920b6c0f28ffa81973ff416482db03ca09744bd802d1482032a21fc3b11005032e01589c3028e032c4fc425d9ffa0b2416d81e50962127c12e81cd005e0f7c48e8963087e0e747ff4963839a3fea48ec49f005e12c41ef825d005e0734205843fa006200a214c06f01050976017802d005629042ed897704ba19244bf425d92c625944b782c9093e0b5c256897d04ba10fc214824512393fee1db88c0948329047fd897a9483071c0e68a1e9317262c0f981ef1481262e25884a7093e12b44c5900783e22682802c14b015928c651881ef13293ae616d82d11d71400e80183b3075e25ba801c975076e2a22800c6490d293ffe2ed8a8c9ffb05240a580189ff707244b2476789aa0c143b34ff980fa054a7fbc4bd1c393fd671080311f993fce0b281670f651ae6273865d028612f435c461784a63f82304c6090c2e14823a6c6c30e993fc63a284fa9fdf12a425184629fdb139c47d4feb89ae1a9c3068fe9861619ea338c4c5199e19c27c6c4dd1f193f3626e8fcc9fcf037c12d4fdb85ce08447ed4fe58a7e16a47f1c51f0c353f862a3817e9f9f13747e74fdf8646082e31784f30d29081e10582cf040d3f7607087509f730c0c7dc4fdb836607527ecc0e108713f5e2c982171eed3f5610b85951fa70fe47bb4fd189e21a8419186969bc713446f14fcf81be3f32283c4cf09e21a742834fcd86160cc27e5c30b1c420f3c1a04fc99b961a1a7dbc4cf1f6d3f1e20e80bc9f8b0ae47e1c6a90675381618d8e049f830bfc35582a29f7f0c6c17e8fbd85721ab419d4f9f85723e7a7ddc2ff1c653ee606f81569a6f0bcc69b85f90dca1e8c3384fb78d5638ca7dac4c50cdd2ece0d98bb29ce7084c7394fb385821bfc0e94fb1855e0cea7d7c6711c2205527d6c4cb1ac13eae0c682049f4b1d743cb8dd51f470c547674f9f85fa0cea7cdc2ff1f2f0c6c10f833c9f2b0bfc18e869f056e0cea7c9c1b304260752338c597098a19c27c6c30b1c653e2627886a10a091da626287689f0f0c2c0ad4f858c8a11927c1c5470ca50eee1d083ba9f0313c42824f7b8d4e374a7bcc53f1ec13dde18985b309da17927bac1951de93dc618986869d9f13b47674ca1857232827b7c2f10bf219b2762c2fb1d8a39c27b3c5b50f293d7e0b982549ebb15041ae4f3b844e3cea7adc32b1eab37943374f4f8b6617927a2c5910cd53d0618486a7099e19ea3a0c74107713cfe1d083b89e7717e47034f3381ce10ea3d2c7a50bc13c5e2688f169e6313c434e85049e2f1b8c1988031010e034400c4e0785e2381c3364f098a8a0d6a77fc4d106613b9e20c80bc9d9f16cc3444ec59c4213740ec8e329d6b05cc12b4dbf85f608746df4e9f882a1182742c4cf1ac10fbe1d083ee9cf73a4c1ee4e7781ce0962739c5b50bc939c615c833e9cdf1ab4735c40b0a11399618e86a30679398e02c8e468bcb179434448858ace2212730c319054a0cda724c89511de05844384e379e16074a345c65d0c3e089c3454e3586320a9419d4e258b761a2270ec0c302a1381e70e82469c070b540f04ded882a10da6f5c07902a9377e3568dde9bc303b41984ddf855e0cfa6e9c60f0cf53706306867a8d171c643454dbf86360cf26dec4d11d4536ce30f86869b431ab46834d83894210da6b0c4ef0a0934de17684bf00fa03240aa4d0789961412672c56d1eb11d063a087a099a30ea42594ccf8f3e1cfc1dd4ccd886e332601c8cba998b0a946504cc3831a080a660c4d102b932fe02c836e85470c64151833a996b14d41ed4cb182723bca657c3951c0d32b642382410f4d325e2218716992315740c34c7f816a08d238bc0530e2e048a611c5c9030e07ac0544c1380ae285a5e9c4291e1112563618494979b154c2bc4bc58aa63aaa5d9c2c10dfe07525c4cecf030d171628e85c496c315245b043e18a6a0f822f7c5ef04692e1e01a835897070d3c2074b7b8a560f6a01dc54900760d7a5b0c03b06b92c7675e8b5295af14d41a4816f0756070477543978a760e5c0c54ad5807238920c5c03503152b4e29983da871b14ec1c64ad18aae3cc2423c241108d0e462b18390908f14cc0b847bb874616323d3ce7705290e461c8825e871b0e341ad47899f8e01aa36bc04b00e22e221edc01f038e05ba186c025047e05c20f4cb870dcd05ae0228f76819f) (ReplayFast.packedGroup 6 0x2a862c88fb4953b039c21e435186a2152a54cc34f0879065e290862b032e0a02124c24903cd18ae31586350a412a461818330951b0c5c7394a898cba3a32067c535019d1cce1c3873294ff0e1c53f45af801e16ba30bc6150c2d2a1618b8e24859314cc1644a7585fe3f12532c4151fb1296e0b18ff694af0bbc70e4a5386023ad2132c02704c900960128f28949f01047a849c385e6270a4cdc315133525a618289688ff30bdc3fc4a418092324251dc4c11edd28de0128bd2943f01346584a1b89ae3782507c4cf1e6128260238f2093f337e475b4761828e1d82256c2fd02b50f462a183d08497092c256443f8a8a10fa4f9c2ff1f6d27b626e8fe893c30e6c782437380b60dca4e9c4b9080613ea4e1c4c71ff126de27383ff1e9d03ae075815e8c2f08a4076861693570c14073861904b126760c68ef4933713ac6d9499589e20c8434a46858c2a10ea248c3071e2d09be6ea86890d0a124413782c08d0f3a2c343498b863e330a2f2c3130b6a08542f24987892e12844bec6151e6525a63078678902f0c0440b496186020ac40b988179c063ad23fcc4c902a51f6631786508c4f16941a045ef8c5a3db21e8c03303ba05fa1e1c3c307a212ca256c0b50bdd0f8671886e907c110fe01c8b4486e30e6c66a4349804e14d41a542db809a02cc09c811e85a315a42e042c9848a05c2056c00d06e1025e134871480cf270c03087d905b6129c16884ad00ce006c028804f009601341018461012e1f8c1648a5b14a6274c056844910890b26033801b05a2013c16d804b04061f8c04b80510fb226743f580ad887e0fd41c487f8812f019c00d8051094e12b402684610fb2189c05681a9012d02b602880ac812f006c028804b05a2013c16d820313160b24408881706c6261a033c9ab0fb2129c256896913360f4c04b8ffd00a2013c025804d08c202041a4843f0abe019a1a4c14b028e02540e08edb07560d244ca40978fb226ac1e9899b12d227844db806b012e258415d81b0812f3b6c3ec814b028e02540e083ab133610fc4be809714362a341a4c535069126de4d58edb0fb2052c0a380950b3a25a4028804f009626da4f0c9ab0fb225a40d08f591386189c0258066938726ac7fe49bd824605024dbceb900cd26ae00680290035266e0a3814b03ba02524cac9951509025e0a3814b012e0eac04a81c1133614a41a48b3e9337177c5444349804e0d224beca09149e009c4cd47f992fa295a258c55d009217245c442c985b60b243fc81a903bd019e03384b1094e127c2568ab7154a0f944d0406785b60b44102806684bb009c29a816e815b294c532804b04b9019e05480ad00ce0fa454c405580aa3b624cac9951511189e29b85870abe14842e084a705a20b5c256862693371f640a3814b012e02541d581c103ba282429a8349869238ac0b7430d8a6a0c324cbc9970f7203143e949978192031c3d9497b8a520d221c5c38b12f51d2e3a5866e930b0f2c72f497d946e07bc4cd497785420acc08e4975822e05024b8c1ef0fc525a61e78eda8fb325a43ec8ab307262a841ce8ac112e22a444ba8a1f0a6a0ddc7d489690fb22acc1c98aa1073a2b044b88a9112ea287c29a802706ee05240a3834b1e5210844e1802b01f208dc0674975805a25a43ec8ab312ea0e74560497592e225a40a4849f095a052c4ba843712ee25f44bfc05f003125de3ec8ab312d225c45488393154215444bb497592d21f645598393154215444b88a9112ea25de36d89c292eb05240a3825300d203c24b8c7d915660e644b4c96912e201344f0497192d227e402e812d0f6925a64b48ac120062a444b7c3870fd525a616d82c9028e052c0d481ad00360784014809492c305240a5805b00311f661f984a7093e27e428184f90fe51c8626482f70cdd02b6056806681971c0c39040ad87ce0f9455240678962129c24f84ad133626841f18996803725fc16d82c9148205240a58ffb0036051c05680670fc2071c7fe802b1356053c3e640678196019c1fa89f300361f6405683ab004227b40e38cb50dd61b2c214896092c7009c29a8b25196925867118984815b1fac4b080cb00ce0fd416d82d112d2082410280ad12c525a6065806707ea0b6c1688e23142e080c4b1c1a112c5258600d82c905a240144b087e303de25a40cf833714c1258e4b7897706f625c23ecc40b00cd10fe3ec8387087d1f665428381151910fe1bc8a9c87eb1504017839912c5019e1fa806700360b6c0a482c90296067c0cd81df12ea00640558a7505920b5c01589bd04aa08fc3fd40678962127c1fa900307b2006c16d81490592051c16b814b147606840cf819b03be0064015806700c609543ec843f070a283c4db87cf0f6e030c3fd443f951a10fc50d4b259c560d2251dc3f500360684800497592ea071c0554a0f941e25ba518c2ab022e18dc14143f59c460fd2502c38f1825261e25884a7093e12b44b881c714250fd616d8fff1d36006c06582d10406402c1fa898b164a261c4ce8b7b0dde1cbc8018cd9146126764ce81ef1475261e50281ef130d0fd674d82d105b6080c1fa500b85a20b6c1018e9b003625a44b081ef07e9402634d867a87eb05240a580190962127c01783d910260fd40338810887f071c21f50038292052c01780188fb321043ec807d100140062ef8976941f071c507499587ca)))) (q (q (ReplayFast.packedGroup 6 0xba474e50a58952126c21d50a385e60542841c3050cfd1ebe84187ae8d0f1a1c27d50a1859a0b0c12b509f89ce0c4c74e4af5802e004404c43b7876e2bd284ec4dd0cfd426e1898a888f8b11f43e24ed185f23b42458c4bb097a22c25a2c30316893c9e20c8f26a1331064091484390861efa0eec1dd1fcd054e1748152a12f121c329509585d64062849c47d08ee1f0a3e2c4710f89040620e8100a12312e425b884ca0fb41f43f0508f8aae3aa2846c03b04ad22ce25e84b9096e22ca0b1c7b502c61f32304c3050c1219fa802c7b508f21fba115c22b05b208b4802508b8fc21f344e187ec9e4f08ac79341018456040245ac4bb097a12e445a48b7897612f425b88b699ab1b7c4e14b498a823352490c3b7124104fe09f813d1691422602280969fe73fcc3eb81630f79421e3f481650f99421625d84b9120930c60f981ef1861420e3ad84faa103379415e507f8fc208443f1507d8ed21fd2661c7b502ce1fa2421c4791085004e0098cc28ce3165c17a86709bf7270c6fd832e8e033e4c3808a84a09713548254f7993da3de47c6507b8a7e16aa83cca8520ef382c55050758a7e3f8e7f185a6832b044c0ca8284a0e703840af4a6589ae2992838c4d702b9049e154818d024e262a837c053023541b62a1817e9f8b05d47e2506b811a03740ab50698b42182c33c4ffb85723fea833c53f0c35411e08790468e4b1c944cd4ebf85d60a3451d8de51d7d37e630a8e768cd70c1c6fc40eb89ae0c1c04680ea838b0bb40e28241047219aa832c2ff1b81418e17282468a27144c0c2506183b2088a38ec71d20bf3754767505d85d619ba82dc6290836117a760c56d1d812676154899ca0ab0a3c12344f589ea12ca820cfcd1fea03da66cce1304e9189e184862694af0a4c66c8a569daf05d482a4de786123b5a1eec30905c101d603a83dc970741046f343dd89a60f7c5c183dca0b3077c2c385430b4d415e3178f2a9ccb0bec1108e64a0ab02440ef423184620a0270cc21b031a0c7c70c4f7f86263dfa76ec39300d5381e21c843b0c220d6a6dbc40f18e908ce2e88db6821b198c11982e0818f17e426080c71c0d042618d82fb04363b72003c10d000e0422829c60d088141266f386d1017e4122828c2f11541410e81f8e1114752ade17b8ab6a02f0a4c80b8a56956f1ea43d89043156d413e31b86549b8313546e0504d81fe09ca141c22f05051f1e15482808cef136433b470b8e1606c233bc59f0c1619da31cc3210c710d0626c83410cf616642cf87c6a097183433b50498bee3762821c2f72085411e117899c8e1700b47f04273862a187c139899a8cd71c2c3d1866a8a7b14f40f150458bee1942821c6df0f32379c12186d08c0b18443028208a0830914368503f85de130c0648150a07b0c3c1964e0f85ee132436f87991c1d3f0e01580f09c1f1fe4707866e9ba7158431d4601860a374a2fec31b060a0abc7e1450f8c02143c2fe4a75863629d2767c3131d9d2c9617381d2841316f459241d585ce075202ac20900aa081281dc013001a026281cc3050c32135433f50378a7a14e412d5035879e16b2819c4151c770d3c71d50318a7e16a27bfcf7f0d1140be785866aa05b150c2d4502b8322081a814c2290c26181c0cb46258cca1892813c415204b134c1a78436a047146c2d4502189a6376280fc4d920130c1430790089bc3183c34d89ec8ec31074259432f85ce0cba2d7ca1b0606051c26d8c210ec216bc6f08a90a03b185426b80ed1bb106660d8804f033103ce01580f28dc31b840ea501b8a86387a244c4890cdd4066189832e83a306cc0e843d789a60f5a244c4890d113f663cb8dd51fb1405e6fd832ca02b06d410d81e0818b130c062501389860ba4062c0c502a13dd60898f74a0230c040bd8fc48b8715ac2e1500f85ee379a2fac41b0c52181c2fa500180f24002074c30101d202340ab4c2d8f2e2cce6ea899a8e9330b459981f5187919a63a48668a01b013408c500b805201aa802c41f0965400636287f89fff08a43188280823f013408f4ffd82fa205a7fdc221067d3fe61bb85789dcb06c40278ee49fef109c3364fe98846352a7e2c08d03bd2d1626b8b448e9f08a4799874f0cc63f127edc22b0166095234cc2eb0cd918e631c86989fb313ac5424fc584521d3c18f8665032d3ede30a80e704b53ed62b3863a9f533e6432b4f9d89321182712c4ed1c493dfe55b87b09edf04541b484649edb126425483de9ea338443fc4f4f8cca06e41704f33860205f430982569bf3024c6fc4f3182fa184c12d4f29882a2da2790c149045637a2782c4c905ee3c140a84f1782f6038c12d4f059c221b42776cfdb0dc31c0c3704eeb9bf60cba5c4c4d317113b6e1818eec9d7314547bf4eb780623e7275ac17304b53a6e16a82c704ad3a362c186568beb08b42fa4e1d8afe3872745c5830ca539ce1148e67831a0a022b7c62f0add38ae11580189c4714fc29b86529c3b184c3294e0389a60d3c55284369bf3136c0af4de181ae00626edc3311bb605725a5cb4b05c1376e01880989b67057419880311dd533666fd82bc99ab00d41af4cc3802e047a658c4db18ea0f3c0ae4c919bb605c25e9ce67073d2e261a783d6968b03b40af4b3f85d62a82592c5bf0a412b060dc87ba956f1b1c1964ab3860e024c0f24a1b8606286a552c4a907ad) (q (ReplayFast.packedGroup 6 0x3348688d74819b290437c8e6d05320ca462f40ad9b0e0ddc1c88d750352012c85e8241015a0334035814516b209a45fd41459a2e361c19f8c5f02720ca421e825b174a109c49a40cd9b0e00ac031843d04b6220c5d240ad824a04d4035802b17490216321863f04ca00241bb8379010a121c40f8da9035214c421190bd004e211c377872f183e0d32042c0ad03520212056c6430c7e09940048647003a0de46d490d11b710216321826500120de42118085217a301c1208262810b0ddc2b08f58803b0ddc1f9881f035206846578487088600741c18d87198e435c5fd870d04d2011409786d51eca32b200ec38319ed00263218009003a02141be837103423402042c1a11a05007600e800906ee09942c086470c7e15843218371005e06a40d689e106ba108404280ad1b7202ac8618d931a5a0334217826318160514317845b08660f0c1d18db50b8208ca131c12f0105051616d826116b204dc63a40cd9b722ebc09a82c90dda39b414c832918e902b6004864306e227842c08377005e0d742698421035a06a400e82650c7e0df46d4872d19a6090429981450dce1bb42e487850bfe14440b58c07019a116c0568dd8819b0df41bb8cd31b52090429981450dda39b40668bab026a0a641948c68819b0ddc66982410a660514017835d084203320a2c16d07b6072458a83d31b45033637386ed0b921e142ff851102d6287c60340ad86ee00bc1ae842f010a0f0c2ee8da2810b2af41be8aac810709a414a870d010617243bc40838e1e1c343c185c921a900762c08561003500262c085610012006e33186650a4100260048397003a06b4028801a803b0ddc004801d00120ddc2b080ac803b00742c0863f0ac20d741ad83c9077a10cc1b6401d88ae3c7a004c39704ca191c31f8643034206a40d683f503c600245908b1516022c2c58f8b07048214cc0e4816d0dce1724520833f042a1ffa004c58106ee00bc1ae89e107560e5c1fa81a9035a078c321863f04ca06840048d0b19d632646848241003e071c38d86eb0d9610a45ab804b01090026017837704ca190c0048137024a04bc75d8bc280130e5c1fa81a9035a078c13286470c86002400f801d0d7e339c6558b8b039a2c3c5ea8139067e30ac194887a801316041bb802f06ba27841d5839707ea06a40d681e30c8618fc1328647010600246d48dc31a7a1c6c37385c914820cfc72640098842078c1208cad04d2002469c8be1039e0134042c06b1f6e1fea004c241108e1bb473682990f0a1b4c37586cb0dce17241948c6900920022041c58106ee00bc1ae89e107920eac1cb83f5035206b40f182650c7e190c35f8ce919ce32ac2ae81cd0dee2c3c5aa8bd5009601ac7db8139171605646158243029e2282004c009030e143428885fe80130a54133826303da143c14c865b05d60ca41088083010a051400484c90582033436e815096cf0ddc20546f7949e10a436586f696b33a9c3954b0f88921ddc13486f91e2a001a40fc81f1b260e0c6ba481f86c20df486d472d86e2349235fc37119a5099635f82650c8e190c1b881a9035a06846ac8cb71a1a33bc1be80490aba35741fa83971ac62c3c38d86e70b92061c52781eb01522d6235fc2650c8e18fc3218d670b0200bc1cd835d0d7e2fcc02681a900d632dc09c8fb71736091440f46bf8c86191c13283711ab2160431f8d6707361cb40d08cef0aba1afc5b34731809601aa314c6290a410db66ec836c8e5b1084213835d00722e6a132c6430c8e09940d68d0c8d7f04b462845fb8aba3b32132c6430c8e43746ae8f710c7e359c6a585311fd216042b090df1ac606a465b80271e5e1ca439687310b921e1435f85830342099467781c10bf635941f18ad11ab2011424390d28bf717242c38e1f0962199c6ac85fb182614445278b58a1bf190c32390dd0bba357286ecf710c8618fc3238fe91a9606a465b8265038207240e38d63161e0f3c2d689ed01353dc632386431a9615841bb8f70a1b735f41bc8d92a1b304dc62f50d79a96361c6638bfb21ae33da869cc1717e6434c5ea50d7825e09a41208294a1ab17fc288816aa1a7009c42350d180a23972775cdc702ca3baa84ac6df0eca0cca7e4c31309d63f2484a50cf899a35827f4cfe91acd3dc61bc90ce8f5f1ebc7b850cf9eb23562866cd0106f233da865c4a9093610da864c4ef1d3d431e25085008d0f139c34350c589a610da420c4051081430e0558db904823572860c2f921420cea85fc4cb086e128428250bd99a60de466349f985ca085c2c989f8a1771a9c4f650b989963762826c227209942de10b832e9cef08a414f8e769eab0bac10b85931eaa0cba7ddc6a91f75420e3079082a16b085c19550b3897a1f32832c28d06551eee35490648d270c8c34947198b321eea32ec65d03661c64542506985de05427ffc2a11ffd3a3615d8e8ca08f0c2483442a7854e411a712c3171c49185e18186168593008c1644a5b85de296a50cc04914311ac602986b095af009c56b426f862a09ba345c3150d151d2e25d874a821b05240864ffd8a723ff2858c1171f1542be31d86529f6f0acc7db410181a60402489c4e709c6244a856c54506bd42ae27387f69c2338443b450a98eca13ea849c8f5169311ac4794845806a0d6a421c3d516911f163e287bf08e621122c6d093108506fe0df858ca14f) (ReplayFast.packedGroup 6 0x144416d863b0ace2a9c4af89a1138e17ec274833713f60ca4098850d053201a411e868b129d1446332866108860d9428845258cc6198453e85670c76110c22e836514e5143e13081770b922b4475e81a50a1e2a0453e80a71e9629ca287c1770b922b4475e8ed3134a2b740538aab192e17ea286cebd0bf6110c35843db8026066c0d181a502ee0f2475e83db146a143c28686650cc2386a286cf4b148d0f6e0cd81a5145e068c0bb83c9067e1dcc72987711c620b4c16c850d050205e428a83db135e1b6c519838f08ce108465f8443026a120a1edc04d0272391a0bcc19b005a1994331849d09560db42908a330a8e05e45228a3707b626ba286c665095e0b7c252849d0ada121c760836d0726150c2a38a33147228fc1a38a448027004c74480130002066c0d181a502ee0f2419f87711c62199433085610092161428681f10a230e2c553450d8a1a0b2c16983370a220ca409b85248b0b0b7416982050ace0db45438529069610843938f2f13762aa409c8e588ac3066c00981a30cca0b7416986610ac2386c1024561946a010c299c0a9131914b603487ea8a4b24a4034887e8027066c0d181a502ee0f2419f87731cda004c28682d905a60a0416584a50cc212ac19b85110652149452385130a5a1fac034888b0c3e117c444452d809a04940988e47135d14960248aab04d6144e09b82968a2327d402489f08a1b29cc0248a2e8027066c0d18013014e1432287c5d51485143616982dd040a02a2053c1a50352199433185691f061482009c0130336068c0d28177079217240538cdf134a09ac4c940a78bbe28e41c987ea80270b64169819b034a0a0400081a302ee0f242e4866505ba19840098203101a029c66f81f106ce268a053c6650cc226340f983671485004e16c82d30336069414081a302ee0f2419f87711c62172433282dd0cc6004c0c28a2f014e08142b48c13140a14841c98a330a8628e45748a3e814f029c49240138336068c0d281770792199433081eb0026291c0f88add06cf15a42e5401385b20b4c0cd81a5050219840098a2f014e304c4a485bb1485029e252849d00d20e4c51c89f10a0613e409b88868027066c0d181a502ee0f240f881eb05b20b4c140804d0f0e143403486650cc61984053801308860d9c31185210b9617a42a38ada8a1b066c0d181a502ee0f240f882d905a60a0404f83610cc225242768e250f5a1b0c2ef83f08793172416982d9145a29342a9878113aa0f243b88e310a1a0a04536826b1da61cac0c2804114aa2644330850f14a20e3c50289490b76299a287c001005a1b6c72b8f2f13661084535825302723bba286c5c9149a0f243b88e310f02275475e8665095e0b7c252849d0a1a29542b684871d820db41c985430a8e294452c8a63068e29aa286ca4d0f0227543308a410e5617ec0f5826108863cdc16d8a67136616ec1f1872714b229441cc884a82ef06940d1819b03521dbc0bb8a5d145a29341e4c3c914da154c78c8a6b0cca2f145288f390bd6298c2b383f508af299c2e98a588793154c2bc8f390a52298c528836d07ea29647b985d314aa15a453341778ede1ca40d2819b03520cfc53c8a3d02ee2a7c7b981a90336068c0d2876f067e2b241e4850d0ace0db422b801a8a1b0b74169820508b729e416582d3066e27dc194880e88af06a40cd81a50ede0cfc5478a3d0e5205dc54f855d00920f240c386fb0e7617ec2218ac9005a198c169849d0cc20b6425585150a8e05e431d8ac704fe28dc4e083db827202cc57e43c983522b240cd8a3d0cca19840f581f1158a0e2e2b385ca86db199433185490a410d1e2968423075e0d1a0bbc1a9033628f40d281a30cca0b7425782df094a0b4c24e84ab06da2a3c1c58ac91d82148c2a1854702ee10dc5618ac708463cbc1a3802107560ebc4bc8ab11e3a0e4c101899f03de24aa1c5c1a90336068c0d28a3d14f2199433182d30cc20b6430e855b04d60a041c585210a46150c2a38ac3158e17a41e48ac507b610be0f585ca87b728f4135855b00a2061437c87591ed6188a1e4c1f10b0a144a1c5ca3d04d60b741698569040a2b140f8892506ce01a4493887d089604d44ef82db13810db651e8a790cca0b74257866305be1294169849d05b215241c78ec10a422b24140856904d6081456281f112490cfe01686650cc60cfc1b685490a4215a42ed85d50bbe2b341c58ab886db1994331836d0a4215342b4879307471754549436d8a86151c1b685530bb628fa1b6c5db1e322b3a19fc33f06da0f241d183db178a2a1a1edc91d0cca19842e085671ee62a521e4ca73123a29c21e1c5510aa628d21d1ca35123a28ca1b6c6650cc61524290856706da176c51f83f50bbe28e21b6c36d0bb6177c1d18f7315460fd454d43a380160fd455d436d9502259429285df05810cfe19f834d8baa2a9a19fc5d50bb62b3448e8a9307ea177c55c42c194f60fd453b42678b92337c52183e9146907a60f4825c84c707240b742338a8a42e20abc4030b221d2a0a2c5950b262142066c2fd02ad02b62da8a88810b0bd42c9874a803b0c142678f7a8013099431f864306ee002400e81a9035a068467b8d0b193233ac86680270482211c24386ed17b239b40978299065230d200ec6430c7e191c1328009010a06b400e8d7d1a2e02b45ad81ef21b2361c0d48cc70482))) (q (q (ReplayFast.packedGroup 6 0x1dbc37485c91d5a1e044e689eb13eb00ac026813900d527c654189f1035a2b2c32a89f513f7067452449f5802628a429585530af21dc43b786e90b923ab43c089cd13d602cc02684870272286455749f1957e06b41c48aca92432a5c56c801314520b7425782cb093a26040f383df039e24824f3c2f700fa3eba4f2c2d5058e09524f1c0111e3527763078fe6865b0b94149832c938f13c434849a385ee05524d0c6a91ce125b604f896c93272ce463783e918c126462738a84815b0c5c056498385f638124b6cc310e911bce05f81508d3f1a7c37940c585e603124afc6a912d1222610f8888929f0abc10f8ed09293050c179865d862e197249ac5951519248e16e89228e5b1cb42d3492d9ab635041bd8d4c862b0c5454443af87620ebc57b492b8b4e40521dbcc55076e31b2491c01303c1247e3548e34911731842248bba91130bf419b4887863a221a420c4031081221e3518f9e91071a6c313487f99aa1d9243ecf8d061632c243dc3f90742333a40fc615153920360c68793855206c21ddc3f907751e160b08a568f070c2c0af429b85f20a6a3bcc30504b10a6e114829b04b11d061588eb486430c847ff472d9b9216a2393c4ef08c11bae1568ed08dbb134428246d384d62d62365c22906023d7a35fce1113851ac610a8e788d1713243a087208c8f0ecc62c46358bee02fc78245ff80f23d4439045eb8a2a25b22e5c26b03e206122e1c6191ced170617a8593097619ba2c2c135052915ae2b58bb90896319a2b5c449088e2f022b0c56116d6108c5ba4561884e109462d42638a5e098a2a4c54918d60e04630454987120df46314547804e0d2a2a1c5cd15b114ce1c78e168a4b0a8474045138a061aba288ca55088e29b2287c5cd154d0cfe0f5833e8a1b2dfc79744838cca0b7416986610b82171c2b5820288b72a2c2ef8a8e885f27142e689c687b7098422182da8793199433081fb0b850e8e0b187f286db0e241be8a9e86cf0e0c558434d8bb62ad21a3c5db15450cfe332866106cd0b7e56e85cd00150b462d9892c84cf05dc2e68a7c82ef199433082d0814f3c6458e876e8027066c0d181a500260ddc053817704ce339416c82d304fe198c25286610956118431d856707020d3452a4299870229ca133c177014e004c0d2819b0352099c1e1837702f20e045b08a73146a276c555844b1ec626ec21a865284cf05dc0098377094a12ac2318e1683db0ca4752418ba10e1fca0bbc18b00260ddc0bb8487014e06940d181a90cca198c32985470a4215a41c383a314a1062e16e81a302ee0db42b4801306ee00b42a48467034a121c05381a905960e2413383f5031607940f6426794b208f62ea8ab883db3a040bf41778346066c0d28013014e05dc0bc836d094a12ac319845e83070e044fa417782ee0b64169828106ee0b7416581790a920e045398a55146a2aac135838915360fd40c5833713ea2a8c0f289730652073448f417782f205dc1b6417987020e1c543417786ee00b416e82cb093a12ac28a8381070e0e2431a8a8715360b6c5b083f5031610ec0f2861502fd029e00981a50346066c0d482dd05a629e451e8a5d014e2a7c0bb826b159205e42b38205158a07c422d8a5c82ef05dc53c417986da0de45474177947a2a7c39586f91cda29744fb80c18652144a053c1a3035229740cd8a3d00260ddc0d280a7018207c40f78ac51826267a060ca3d14f2277c13482d905a609fc1bb82dd02ee304c10280c082ef28f453c89df04d20b64169827f05ba080c060ca5d14f20b2c1698176814f03040d4819b147a069453c801306ee121c564826b05b20b4c14081a314ba0b7416580a7040a05de19b89f70652248a060c1a3035229740cd8a3d03e2029c56240138352004c0608179153d030600981a902ee17240d28a79033628f40d18a5d0182277c75e866100921574520872b0bf62b4452781eb04c2143c2218f37158905e60d4819b034606940098a5d02ee172453c8a3d0182277c33284af05be129424e80a7158a155c0f8818502f209ac7608ac882f32b1452e85430ba22b0a053ce89014d03063328661008a05ac1348ad10a9a060c2178ac4802705dc2e481a50346066c33282d30cc20b641e4833f0ee238c4009827f0182154c66f81790cc6129433084ab13ae260c02581ed13d208f44ed8461009218ec568856713c908f633284af05be129424e856d1d820db42a1854713b2278c4f3834713ba0e4c12f41ed894a12ac30e826b1ee6118c0c289db03e21ad44f24179808a05ac792818715a229f454081eb071503060cd82d905a60694009827f034605dc1e48ebd05ba198c33089d101820f0c51a804714120d9452384430c76159c10282670a650306009819b13a2069451782d905a609fc0d1817707920cfc3b98e530f0e129425581790ada291c231844b04da0304034894482f307b4332866306da14845198547148a05e4523826d0bd22d1a0bcc6630cc205e431d41ed8cca198c330854d0a9e0db42908a471466151c31d8a4502f3110c211812f0905004e0cd81a3034a05dc1e4833f0ee238c4009854d0aa605e2009c19b034606940bb83c9067e1dcc73685c90cc6198400983db19be061c0c481eb04c2143c0f6856d08ba18ea0f6cebd0b922b440c482610a4a061c0f681eb19be12bc33182cb094a0b4c24e86610956) (ReplayFast.packedGroup 6 0x287453c82cb094a0b4c24e82d913ee013c09c82551382140c11f84f912720db42438ac9033a28f4140826b1261013e4fb84a50fd600f401f8ab10026287453c82cb093a0b641b38a8f0a06050427c8ad504ae2b1c12088e2807f004c50e8a7905960b6401f8177158a014c027825704aa2b5409c819d151e277c51e8535004e155c648816a80a705dc5628013143a29e433282d30cbe0b64120823f158e270456a8139151e06744ef827f147a09a42ab816b0dea1ba412e81c120622b0c2c988ea809f27dc165849d0cc212ac029813913820cc40278a8f087210942d9893e80a729e416982d913be067413f8a3d04d2235a01fca9f13ee004c50e8a790596127416c84ab007e04e412a89c1066208fc0278a8f08720de42128936809f27040098a1d05ba0b2c01783f505a22b0c1e6897903ce053c0e788a0807f2a7c0098a1d14f20b2c25282d305b212ac4ef846102821fac2248379033a2a3c13f8a3d15aa09a412b8ac7048224ba01ec04f007a00fc0d58a9f14ba014c15d804b00262874805806b033e25e4007802f147a071c547855d009207a2029ca5d133e0b74169819f147a080c4b8403f835600f40278053007e267c0bb8ac507e60b741698a5d1e5a08141448a3d023229742ab8a4f0dea1ba43648013143a0b74165865f12f2077c00f806f038e10a42e88cb5074201fc345891a807f1294255825f0ada385c23181ab027a0304164403d807e014c01e813b0fd50b260288788827705dc2ea85db159a0e1c1fa8a928233014415d900a807b00fc029803d02f20fd41c08346807b00fc0cf803107861294255864b0c8a0d3422f833f0ede172475e803d148e2aac66f8a410e562d4c4d281eb04c21c5c4f4403d80260cfc3b8876f0dd2172401e8a15146a2dec66f8f2512e626644ed80290096113a01ecebd0026111c7a585fb007a0aec503900b16f625aa01fc053006206ac01f819f145900fe2a98119027615e43b7803f1d7a19940bb8a55096217ec2b38510807f04ec0c082dd05a619845338205007d04ee1c0838714aa29440bb83f514ce173453141198c960d32029c031009e014c19c833514ba29641c4833514ba004c505852b145a154c32586450af229ac53687710ede1ba42e482c91e4a26cc4ea80b3027601341548118869b004c295852714490cfe5e685790a9e291a19cc053009e0ce41e48a5d14b2198c3328ec70bb2298c2a08a51070a1faa19cc053009e0ce422b8a5c867300c419ac4a5093a197c33083350a250a260f9828913190b4624e84ab1cd10a2625784a5093a12ac0f7900680a7013c029828905a22ac42ee8ac285a30a242ef834c8513083c11e86650cbe15042d4423d80260b7416581df07a6248a029c04f00a62a3c558813f87061faa060c2dd05a6304c515405380a6083c2ef823d027e004c16e84af0596127432f80c0827f0a24241802905b212ac038813f00d50a26025848281830f647594053809e116c027803100a6176c2ee8ab080a72ad456183850c962b0c00986650cc6152c56780530a9a1482029c0131442009c286404f8c9a00c201fc5b705a100c60188acb035e013a018c031155e129433084ab070200fc56f805315c6117c22385b312b9014e01f8adf00622abc02783810aa2004c514852b0c8215e457087710ede1ba475e82c916a60fa44e689eb134e04ec05980531432030201fc031155e013c01f80c1833e292201fc381002628a42958049007e2b8c4b28f351e9500fe024801314520e042a8852b179a1c543b782611d7a0e2a018cce515c6129416982d90956030454b803113d6118c225837314920a241388945070e32bc5654031818233945718031007e2b2a018c01314522a5c29a8027009e198c32f854f070e143436d8eab15c227343b8824d016604ec71883e10a8e00c421090671241030667283390ae2158c2348ae3159629244f5844b04e21db4060864e867333945718013145212942558339159614ac19f89650ede172423489eb08c63c941b98a4888d30164027802f089f04f4035433f86722b2c1c48abf00a2150a19cc6650cc60ce2060cad51399013e54182dd094a0b4c16c84ab13e229bc060804b009e014402689a70406292455789eb04fe07bc134892515c611a42278926818303045248f2d155e1fac332866307020de45658a970aca0ce629d852081832a0c4f880c113d60ce455787770f221bd437489808673199433183390ada3e840c0801303610ce60c08013094a12ac2318e7f0361030654189f114de0cfc37c87590182121c571855b04d6195433286631cfe158c22186230bd22b8429c852081832a0c4f88a6f067e1bec39d86f91cda1bd4374818105960b4c19c82dd155e172c0608adf040a07c44c089290652280a4c0c01314520df41c08379157e2b2c54b839707ea260438d8ad8924b004c49280091dc9172e0c08a83002628a425282d305b212ac571828108be09ac16d89cd047e1612060c0490aba29bc1c582610182280a1c5c5670cc6198431d844306ca0e040048aca867f1994330833f155e01245208ad11da607ac56f838b15c50cfe2438ae30ab609ac2e58185067e2b7a4f8c9f113f606b45658a0507020e1c5578a970a87285c1fa854315bd28160d68acb13f601441c08aae93f727ec50281ad159528165418013145214ac2a985790ee2)) (q (ReplayFast.packedGroup 6 0xb5e15082d6847b0c6c11e450f898e279a257c28f20990b7e15582de85b3135416c44ab82c2404a24ec4cb1bd90f1e18285c282331a8408c4073878e01ca241c59d1581073e1c98cd6838b073c0e24197863e065a234c2ef17050b5e18f902884570b5c115445b85421d3a22bc5371ff9113e1598df8885f0aac827442d9c42183474c83d5086d10a634d8dc087df038433543e98c1a0c2c0708e99153210f41e9838484170c74351820a87bb197c1ee43e186460b820b7c01f149605ba0f8c96d0e922cec0f88b3087b3183c22043cb85d23baa1e4c6a104150f0e14e8e728753393c15e438b9e1a132c6c141cd839a2bbc0e48af0818f089c063438589ba1e0a1c1c2f502ad0dce146822704e507563cf87a30e061b1c0ea82bf06550db62668e7a86cf111c634434d971e108c5c6434787fa3f5a19fc4cb1f11091e2fb824686730aa47454335880e1402186cb8516850b7e08b8f4c85bb1a9c74242d98c1a3762169c2ef02c2405a168c4f320ad0b262038508858308fc75681350f4d0a661f18b36839b073c0e68c1c85130fe41f741078c32041a0a2c14510061644404427f87ee1fb213ec81f1cbe3eda137c229053e0962134c5a51565099e18882111bf506f60de871884af02cc198424f8d4205e2122c4ef0d4e141211ec2b711110816159814083d31b7c3cc904883b710ec4c78436830f13747c689ed025641ea0c1c6df0f32403c6f8866c82f313447c04177908e17a437387870c4505ae27885c680cb01944bf413b8cf6125c2f7869482570c246f390471c66047e2cd852081f7159c07d8e32823318c44ca40a19d5e10b430d409789de040a03fcaff1a0d00ce01981db049e3f8201ac03510860d7c2a2867e80e7162403983a880a713cc3178690809f0a8473e403f805e0d62002c0050fd50046059813900560f82002c005002200fc008800507020e247968a9b07ea2a8c28783c90bb6295201fcf2d02f100f61e58cc88063139c3cb87a11baa1d6c34485d309f5004e146903c800f33942304005802200f4018865f0cc200fc002852b000e27d431e8013148e28bc4d7854f1d5a04d436d86ed0dd204145198e530ee20c9c01785450af21abc1ae838109ee108451a807f0901004e00389f50aa6004c04b87eb07120a6413382c080270b64169800713ea004c16582550c7a0a04002804f00a602843f58389070226fc4dd83f502ee10ba050c5530cc6127432f84ab137210e41c38a7f1c4e186c4a3853f0b222712029c26b0c7a272a027c5530a563ab409a823f0db61bb43748e6d0ee20a545e6826b07120e0431e8aab15762a541fa817705bd001e0028007145e2744097804f135e2b544b78a32809f3ab411f86ed1cda0a5431e804e800f001400389d700a626d431e80a11501025e4da86db14e1014e56a896f14e1001e003805313522b544b789d880a73ab409a823f0dda39b414a863d04d627a2003c52b094a12ac0978269008a1e0453f80970dea1be41c086e91e2a3ab431e8463000e2b5470b89ba800f2a542258006800b004c5038553141a12bc252849d0cbe19842558053139e27d44d681350db6284401782d10a8a0eac1ae84210c7a27bc513826b02321be4366872b0312284c0008005008226246098a230b9a28841e98f0312cd04667368e53052e0c9c35784f704fa1204509807f888632fa029c553002609a40228a7f14222b544d68f630c7a112c513403f802200f400984af094a1274255834d007e2834503807f00a627d44e78269008a29fc04b8a1107120e040558a1302ee0fd451185cd144101fe0098a0d140e01fc4e7812f018309a47a1407f8026289416c82cb04ae15cc25784a5093a12ac4fa843b135a109c49b83810ca6121c509403f807a00442b9803f13ea014c03f8653090e03045228427135d01fe24e84ab05b227d421d805300260b2c12b8573126e425c03f40c18022154c01e803f069a004c16c82cb04ae196432f866100fe2f3449e893b0ee21dbc37485c902e205b400f82f50b2600040c387151f2606cc2da826f0dfd01fe00982d90596095c16e849d095605e41c48381005e2a6c5548ebb07ea04e4551843b05a226ec1e6842712e6079c77d403f807a004401f80510ae61e34329403f807a00443f584a50956118416982d904fe004c16582570532060c01f8381026e2aa451a89db010609a4236892e807f0e04554824114e5004600886630cca00fa029c01300a6283451282431359014e4e48241048a26d2027c26d148d00fe2be8fa0802300f400880130362287453c8a5d05960b4c32f89f7066e0ca43f5804f007e07040e48ac307a62a3c1c19035156100fe4fb8a5d06521ffc11e803f151d013e52e8013143a0b74165897903be071c45e403f86f23cb454f4011807a00fc027819d0026287453c8a3d1d760044015802f13822a3c11f830d0dce1bb42e48ebd1cda014c08f807f159209ac2c2407f8886121c54f83790bf5014e51e82d305b20984140872b090e2a7a027c013143a00f453c803105960b644ef804f046e095c12a8ad5151e067429a8027147a01140b886e70b923b4c31e8ac8809f277c01f8013143a00f453c804f048208fc56389c115aa00ac547819d147a01ac0288a9f06f21e42027c03f007a06744ef8a7905a60b6413f8a3d04d2220409589f6807f00f401f8ab10026) (ReplayFast.packedGroup 6 0xfaa053c2f5014d1b5e1788156892b125433646cd863a1a8c7d846c985261af618985c28d4b164c380469d8bf227e234ac313042a3734542462786263d522f1c6270d661102131c2e71ca900c613180310bc51a4610a83111d390f6e17b83db213e174484d468b87fe16cc84d467b8b260bd41ff874a84d306d410d82688cd7036471d466590fe274a331c6ad1c69196617582150f29191e30a90268c53185414d46078c6618a22ffc5a10cfd044e089808e8b97112c6b945c38e3a0eba2c3c3ff2151061e34d80531f1a15a4185869b00a60d042c381868b530454710808f8112023c00c45a58526150e2c985428b2f0fec27d458989ba105430c80ed0875161671f8750806b0c2c26e8035070a00e421f835f0a82151a1f1c2a107c505e635281788af31ab436e4567899e1aac28245078a0e1a747e545659c7a00641ab84388abf0014259455d8e9a11422abc05100d5154e1fc83ea8a6b2a8482f87968963085417583f9096114be2d98f7e896316dc3ca406f869e01bc2fb8e032196163c2ff8ea0892b17dc337858f1c050cd626683348913133472144578b6215ba21ac6a50a09104e17c8eca87c708a43bc43db85ee1d2a037c4d31e0a1b4405f87a120023a5a01bc03700dd0ed610d898a876315f40b98dd108ae205c0dc86070a410ebe17390b4875b139c487439785ce427a1c8c44b088e2f921c7c4410d5d0d2600c80f101ee021c838427b860e057213cc6a1138d098e3bd877d1baa1e6424441ef97ca111c5f841cd808a3d5a0c4c4d11e21029e2c980a683030ffc74e40af861610a2053c3ff0976375a037c3af15e5010603e8eed138500de1db83af0c8d00b617a87690b2e38da012c5931bad008e26c867e804300b40d8401f84f609e4170401180de31ec01b8c5d070e01bc63d803718ba008c6198bc5003e0094639839318ce01bc63d80231866154c0208c3f006e31743b7801107c6008457c40258082062461f4023808230fc00f806f18f600942a88c670726008a012c041187e00dc62e806f18f614a405785d50bbe320c63981cf014e004601b8c5d00de31ec29487711c620d2c210876f1d7a007c1c98c670a1a00945a98c8716ee2f0409c801101661bc461440af806e3174013819b1851007e0378c7b0302319c2a8801f186600dc62e819b033e30a462780af123a2ddc3b8876f00223af42b241818692007e0c0800b00de31ec01b8c5d003e30a40d18c3f031231cc20583ab079e2be4010897b1c621dc45e2418980de0f6a0c0c01f185201bc63d85db0399010601b8c5d00de155c63d401f80de31ec00f8c3f006e155c62e4037806e31ec0c0803718f606b40d48c3f003e30a201bc037185207bc1cc8c73071e319c1f28b3d008230cc0ce8262814f3c1c633403783de06240538c87086a10fc01b82531b9201a407a40a783de0ddc1c78c670aa20e440538bc087230e440cd8c32872307bc0c480b302720e446438527009a0ddc1c78a1918cd0e4621a86f0871f0dc41c781ef18f5098e2ef8c3e83df07bc145857303122b5432941ef989e07bc0d28c2883df313c0f7819f186507be627801f035630fa0c4c1ef1852098c0c48c3f00de31ec5bb819d035630cc6468c4e86933cb4619426380de31ec1c0838918ce31cc1fa81cf0ace002a0f7c189039b068c61f418980de31ec0c483f5004506262ed800a80df01bc0d48c2880df01bc0c0c1a1186501be00f81ad187d01062a9852b003e30fc025806f18ce0dfc02080690356313c3c88c2717822ddc0598a18808300bc00f8c3f00d606ac62785530f22309c020406f805e007c61f804b0aa614ac1c7806b0356313c1c48c27211201065bb81391781007e00f8c67008231741b88c7b0046007c633804118ba0dc4037404180820604639404180822cf400f8c670bae320c609839507b506060208b3d003e319c1c8806f839e31ec2ea8c828083009c00f8c6700a2010463985df1f1e31ea020c06f15f201040f7809f0686007c6338051041e06041c981cf2016320c1038ad110221bd4374826304ba002c0e083cf1026026c1a2881514ca385a037c0410a6a007c63381c7196a01bc373816f0b920ec45688c73039e320a011c5df18e5007e011801f06f2317200fc023003e0df4639401f869227841d5855d0092083c0b483f5072e002c57c81cd0e36007c37b86e718462cf2011c349041e05a40118c73073a062462e83f5072e002c0f181cd100106261a4802318e60e742bc8189035e313a1a4cc7b0a5e17544fe89ff004631cc2588b7b0dce1bbc2ed85c91d7a1cbc0058cdf0bf60fd42748c5d12c60d241da83ad0512104c24a452f870231ea258cc7b07022be429586bd07c7172436b8cdf1679008e01183db8bbe31ea011c3e5167a0f6c57c80290dae1b9c3948ad718ba0e6c1e9800b035e14bc13181c9189e008c0b68b7704822b5464343db87c6320c2ef8c7b0abe17740058c890b0e19242588c870dce2b4a0c4c189015e2dda0c4c55d0092004437a873503120f6c2fd4579835e2f040c08bc9189d159e2e68c828acb2d4c5e045578a5206ac0d1819d189e30a46199089015e2f145e08b7700221dc22a7c14709e610541e28a6480131944004865687af101c1eb4547861642722a1c2f5042e42043374539898a164443d866e8a27425481f451189e618bc34d83230d29))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc2fa856f0c5e1a6c104809104520a8479940918c26033400884f701220acc70e86530eb2054c207853b0a6e126455240918c2605f40668011036a0c040a985a303ce374404881ff03260c8475b8f310c9a0d442c6415389ca05f485984f7081a0ffc27d87650ed61b7c3cc86c702a6163c82e87f482a706d418081e71ba201e410781fb02a60af4617826b0fa903be27b83ff1b6d007e31a81e9019a13dc00f80ef07b21abc50083d90d5e06e4192842f03420b7a0dcc1730bea0c041d88633071e1d340dc8f4f03ce022c048805d1c550ec615986550afa1d340d683b081df18d40f487b508fa1fac3239004803f18d40f4862f003e040405480ef022a13d2077c0630325007e0f4862f09e6198431a8301200a105430a82d106423d2407780db003d18d60f486350cb209f43bb465980d218d680281e908820ffc3f187ed0fea16dc32c4609819a144e27b840d07fe31d21c7c2b3071e181c30985810cad0c8620a845f00b23caa00fced50032391c0a5801f064111062fa87672072110426a811f069218cc1588e8088d30c4c18788ec8813136430441e980ee03340f490b30ef620743eb851310760ccc3b286df20d202fc8198839103a02fc41d84e505de0b640ab883c87f7409c31a903283d301dc06684f721661dec41b881d0fae0fec27284fb0eca1b7c81f883b20d202fc3cc82ef088220f4234866d03d217dc269843d0812397c055477b87fe01dc06687e50f9a42cc27284fb0eca1dac36f86c71b8e296c00980bf0f6a1f9c15589748883105426a83090c1a0b6474c844119991d8625e84b711311d66231845f022a285a39ac4e70f5d188631088588de3243c23c88788cff00bc65d46218fbe20a4821885e8c170bac17487dc8bff05243b0438f8c5e18f41c745898612182c2ff43e18ab609c47d3862086930c242bd8649023e19fa0c9c7350116006206cc9970fb61f0c061882280ef0c1c2c480d900ee135c07580e102be021c10282d081d319840da83e081bb0c1c00c843101ba057a03bc0d90b1201dc08b82df03261dea03bc0d901d203642c4862f09e6198418381470eee3dbc3bd8759022210c46e486f11daa081403b80a906463a1c2de834903fe169c70047838c36194a06cc58901b240121a4c5150a32145c11a8eb081b30b4431784f3082a117c02c84d7203a03ac183878101b20d223c0c3070661142e28588f28ef718bc279812908c6107413d4759822a04443c045898fee37243ac87e90ef6162427380cd0c1a3ca434584b910421f0417285b305263dfa3c0c4311c411df6848868a8ef71fa46e49091019a1a2a3acc7590fed1de68588f2d05bd1dde3f584770fdd1db6146882e8eb3372406687e90fea139c17581570fd91d4e41d883d1476207213dc43104f51d3e3a78a6482531264094474f9e123ca2124c2d504911d362d1859d0a411cd639a8018865b0c4c196474b836a086c0ef47498c9e093432a457f8af615fc29047359daa37f238dc1b504361c6a397c0f70032021c1c24729802e1074668471b860e3f1237ec1b5043637d402e90110df9004e1728012840b04541024431810e10c21eec22f07b91bf604380188ddb014476e463992a6254451d8932877311e448643a388f223ca066c4f7019a062c10584f7019a062c1d1863907721fd231cc7f709ee03340c583a30f9a0ae437e87e313221ea43cc86df0cce0bdc3688721154217dc2c787ed0dda18e411089608ddb13dc066818b0f9a42cc20a8f49017e055403c822103850ee63548ffa85c31054269897c819b0b84066823d19850b860668983060e056c3f487ef05c21fd47e68e2101a2021c03284770fd50b8607487e505ca37243f68403060e056c3f79091019a06d40a385910bf228ec3ce879f0e121cfc3768661064615bc17085b1044a1e541d083290772109483146ed8f2e37542f2cecf0fed142e23b88ee89eb0144232420582220062066c0cd040a286c80242058fc61f946e487ed0bca082c3fb84f50a161fd2066c5e5019a08142f284ad041618b431c4693822203440a046398fde1f8c3f287f70dda1fd2074c0e9040918b63548ec48bcb330c3788205060e330c0ad8dc90bca13cc31687e90fde1fb43f187e50fea085420186591d7e16c431c87e68c5b1bc431645e599861bc4183815b1b9242ac3f487ef0fda1fdc3f187e505ca085420185e51ece163c3fa8f8d0a8e3f3471084770c7a034404387eb1ede0062102c0df02023ee40438019022a0812316cfcd1c4203440438019022a061e317818708c9142e1789077132101de0438077093609ea063c28f018d13d635484dd1c5a3eec0ec850a802b01cc27a400d802a003407b424b89ba092a2f7c5ef0d2510c6046801883bb137406f860f0566420c0ee838484971c6c191830b028e197c6f0869b0c5a27b47c686030c1617ac1048b4b0862092c11a8af5070918b6185869b13da19dc1a086030c591c6e34d90470256379c316c2090c5a1a4a335c4190cd517c62f88ef88e3312e4345411f8b42047a38bc31f1f551c5617c8fbc8dff14643a946fb899a13f4203855e8def013409146f58b1e3db2378c30720d51bbe785878a8ddb2644375ce0b14751b6e10e86ea819b037404680cc8d0713b47bf43b785f23e5a01bc037076d15b61cf856d17a516e65c38e91169d15662dc86830ab2) (q (ReplayFast.packedGroup 6 0x88c20683ff0b6e34aa170c6f50a7a0b843c586f707aa1bc23c5c21506220c1430783d9203e008c272858f0f22243c46483ff0f15159644785c1113914f629e87a709ca15941ff80ad0d220bac48c4565897a1bdc50d85648f4f149480246f19c9e1bc237bc4bb096e2432378c3370d62231a29ec3050c1e407c011858f0f221bc434a853c8deb330c61090868a4b13cc31782d10c8e1054141832108be391c72d85248de71a6c3ec45658aca22721d6c899121e0eb430c46b985c201a413e46178afa194a1f4c6f702810f4e31886ae845b18541598edb045a2d1480e86170606207c214903907d20f4c2f58583215d17ce17986f3050516ee2cf860887ef38942dd83a107ee1ea43d686b90d861e9a11ac5f30469137e3fc872100f21bd2115c4df04551ebe20280848f4f11141f541d99712076475047358c3e100c39a40db896e1a2a05ccf2701b602e47a447958562194a108c165214d0746173821103a11a5617481650d291e461888215136d06de0db8dfc8d2b12f434a478d84462984620469589ca1a523c5c2e7096e3a723c4c5c11bca0cda34ac3ff0d2119de1598615089e39dc32b8651045a374a2f7c2e70d29159625d8e4f0d610a0e30a902084872e4411f8243194a3f8469a423b89a6159211cc10f0505074e2ec8c48838b06cc2c9865b03a608e40e285ee83a7196c7d9823b205e074a08dc059023517162e28eb90c35186617486948c0708bc06a8ee68bdf084c5d9459f89b214421d3c619204d0d0631583a6837b0c8c34d86770b3e0d0416285ef041206f429045ef8d36180c747459f8a3616fc2f744098b3e10223c3c1b3066e032c592477b82c20afa392c3130e4904ee2da82151a75038e09d860f05660b3452940d381a6038c00c477789de15e23b4c0bf1bd505ee0bd80188a730bac29c43bb87761cfc3cf872084630c7c0c682a90c5608c221dc4cb0875060e17b81828ecf0b1c0dd8dda8ebf0a344324745842e1eda39ec5d718f11c2e35b872e87bb06d418f83dc83af075c4f246e18d423f7a13cc62f04f114d617585348ceb0c0433a46cd85f238d235fc6150cad19ee0f988f482770c0434d860f12d2411c2cd813a85ab06ec2d4425985aa0b1c12c467582e61d2a1f1c60f07c5196623983d481ff03fc3f3463588e61fc217fc2ff123d1826239860183e61fc22fdcb330ec516767fa8eef1f99165625e868a8a231aa430041f383e61fb215fc595042e0b9c6fd82bf0b3907ce30481f30416330a0f9c3ff0c12007c0f984f70a2210342fd460983e61824661823d02c5182620186090fed184e3548f9a8c13007c0f984b909ce13ec3b586c70eca1e6436f908b0fc241f430487e9062642da304c30b0d523e5a2fdc5ad028a31b22d4c31f1d95168e35f87f480fb1f3403e87e08b430b9c44741f383e6082c2d040a78b6e029a2d0c7ed0fc61fdc273801f0fc2100c49a459d938601f437045578aae22d22c6c7450189155e3dd88b28a9f24643b488c88a8b21e423e89028a7b286c44f450d88f2243a241c7df00fa202a231c5b311a91166330854e820f1774083438d860e0e32061c2ef0185092618082488883139433d4431822216a2209c31908250f5e1a783d6865b059c196440f856627721eac01f0fe10f0e17c86cc876b06d41da43a7863e0f0a050c545014104ee34d813a838b196c0e241d585ce075203fc4cb00fd0e1e1c3850c863b0a4418e41f3803e07ca1afc69b00a50cde1888211065d0c76174903c814f084c05342cf8c961c2a0fec5f50c2614820dfc3a7037d07ce27b840d0446330c53083ff186d04267fa8556819b1914231401f803e042406641f18b660c520f0c02f06bd024625c809083bf101405640cd8152007c11082fb1cc207cc218801f04420bec0668459033e066c0d08337059e077c0f083d5079e0e7a066c01f04420bec06681f1063a07f419b41f18b8e07c43f141f383fa007c11082fb019a0cdc18e84f707fe103c2e387e318de2ce40f98c368863007c11082fb1cc202a40fe801f04420bec06684f7081a0ffc2188459066e0c742e3899288630ffc27b840d003e08840668b39186e25c4617410d836a3b5c0da875f031e08240868192885f14dc29e43b1892e3cf21c7c499092e11821c6cedf08610da62ea8c6e86a305cc4f28df485bf10541a482df00d50d26017802b08710b7e02680511d3d0a8669383871a2107f615b801e83f7079c1cf41e9884a350a0f3c02f2159079628a8b4083733db422f417d9dd2041c6d685d51b61041e2e885db1b5d03be24c81291cc6117a061c2270186415200fc01f0fd1024620180ac80ef13540834065805e0e7a00fc01f00ee07a42fa80cd036a02440be80ef0c8e01942ce85a30c0e15fc32a82b320090196323830103ca022c802810100c905f600f8077012207a42fa80cd01de05f42ce85a30afe181c32a864f05661854802417d819a0ddc2fa8a03036a07ac2218c8102fa06e47a381fd03f63c8461a819306d231a42fd873d0e2629020dccc85090615fc2e68c7c82fb0c046f940918c1201de048807703d2033427b86af0bea0f643078441081a0ffc80282b31e2e05f42cd86750b42181c32983490eed05f627b86af0c1e42cc841817d0c3a1cd43fb417d892e1264638865308be0e3462a815388461fba048c661003e07a41918f2109e6) (ReplayFast.packedGroup 6 0x3edc85281691c9a00b418882e71d3a1e1c03b83f30b1e01e41d98e831eaa2412016c8f911de00b454c88f082af243447983111ea900c601880cb0fc2036c1598023014e1f8c18284291bc211ac2388157113100c601180a70fc61f84065821308e2036c15984f71c9a1abc01886150ca23a3430e88ef0422077a109c023014e11ac06d8fcf01961f8415984e30fc639341098fb7207226ac0b4858f044a1e1c47d89491125084e1d688f284233f24481403188d6243c48686790426164c2da831705ea00c2065c3c305f2008c3f187e1014e138c06d80cb042212b422787f50f9a089417a87f702861972108c02303a3057c05340cb81b60acc01180a70886032a0abc60f0d461a6c80f86570b06252c133895a8197144424f84970b3e1aa44af860f0cbe194432b85811f321a7c2f585ab0a3e162c209863a80ef0cdc06581d08047036c108802303e21f32011c0db004601dc35c87f109c6084430a80e7057e1f840ab847107fe13ec25d908515322402108c0db004613dc35c80771f6e185415980e704220c9c034814104fa01340d480b90cae3a041e981228423036c011861501ce084414d87e88423053416a80db004601dc35c87f109c61fa41db826f0ec61d946ea821113361fda16ac0db004601dc35c87f109c6039c45e8629076e09bc45d85fb0fed0afe06d87e9095a1f32137c0db01ce18541ff84fb0aae11c454c88b084231e64108875d106508462e088ae80ef01dc1e384d501ce0acc4be841907d1008e01182098fe2057e23587ee82af1d943b587990d8e42dc187815711d5008e06d802301be07c47e782090fc21bdc0fe815f07fe145c38f87230f321d6c27d84e7042108264a787e883e3037c181814704520c7c16b826e82bf040406f830309b6057c0a8c05d011d008e011815105aa23220a8c02311861d840a880db05660d0445d846b118a0ccc460840303e1008e3b0815101b6008c44c838311260b9c10b846b0566082444d8333113e225c201909e80471d840a8820900460afc48980db068211a4179821703010afe06d82b306660afc13189068047036c1598151072e167c0119092872f054410483831fda1994478438382a229d406d40238b3e008c285434185660c1432f80d307c5008e2fa860f060a102401185990c0e15fc32943338bea183c18284090046166429086070c2d0b560a882098646036c34d82b30c1e40240de8625092e3ea434b4151916e0b5446188c7111e0ccc3b282f70dbe1e647fb815083fb0acc2fa862f0ade16fc2de820903fa40dc32942d588821fd2069c2291eea034c141c14b05a9094612886d881b71ed4020c47307aa0102062c60910ed010602080c50c02138c304887310ee0e0c43440c580821bc40628a1b01b611042a740db818a010450d83b8818b010437880c509ca0a0c02080da818b0d0406286470a4a110429e40c58682010417080c5072e224c313888e872f139c1a0804105c203141cb87a10b8222f41ff83da872f1b143ad900f0dea17ca1a0c04105c2227446383410c8e14942c643418082031447c82e10d15031602083c30de20104062891301b60a0e141847311890a0e04287af07e611e42398909113601bc47f40db88e62442062c04105c2191c27380c5111e231c23c88c30c2a134c8138415030622fc3b28596818b139c02080c5050602fc1ff82e109f602143b2889d0dbe428a062c2e10b1a110444e4041808217f406280db1bc21824439886f10d221e425c8403042e0e5a06dc0410bfa0314304887310de218415f8868818b407c2cf80c510de21a41318878818b167c80f80c514360e8c1a088c901b6230a1a0c2630a19031631a84e508120c1430780230b3201041a0859f203e03142f983a707fe13ec23e84bd112917ce3b08332818b1dac36380c5117622f418e888e818b1dac36387650dbe145c44980c5097a17ca28bc469216d102628a851708111bce35b906e8de31bc443446a3860a10a2312c69b12d10ede35183b68c33302c2248d9285af189416b41bb837637f22ddc0a70fc601042dd861902c516ee66186090b76058c3fa8dc90de51e2628c85150c7501063f180a700821e241e187910c3207743c5887710f2218404880ad10e60fcc202806f10e11e463dd81dc8f1712ec25e88668f1311cc05346798b82230a0abc5c11175010605387e3008211cc437861909c62184170887703ba0ba4358869102ae1c7c23883f310e61e6424a887080831f8c05380410c3221bc34a88608c33286c0ee404180820f643044041814e1f8c020847310de21a43c488768083029c3f180410cf2138c239886110f218644374679814e286c23981dd88d621d2020c3050fc6378480f860f0d36182433c858f10e621bc434804110c1031647980c51125029e3f881dd0fc6029c00f820b080642ac3f089350fed029e0ee87e30fda167c00f87f5014e1f820efc91903be240237ac0bf0505191e0f988790a8a11e4323890e8de71f8471780790ddd1bc622088768b1b1104199858d12191bbe0d982130dde17022a7c8690a7b11e446142e1897612f444e41dd8fe21f8c3f482e103b908462a7890683bb07741ff821509ee007c111840d0b5a051469441dd87fe07cc159821509ee183c03b86f3212213940ee818b042a0c440568211113d07760f982b30c1e1bcc2e384f703ba))) (q (q (ReplayFast.packedGroup 6 0x1fa418980df05ce01c484287e7005a0c1c197808701d601c426b8075021e065406e861d0d0e017c4204055830208dc0b484e30026217c235885900e201520c0c075005a0c1c26e8269030206f430680e1065e03ac74c843d010e2da465d841900c203720dec02d00ea09a43be817a830300b431687e882f7004c3fb415782ae296a0b4c3d50059057e00984f70bc5043601680e396920f52056c013055a0f5440540a780261f2a048c15f07a901d600987f70fc602443f680750fca036c053846b0fde11c440f834f0fd501d600990ab0fc61fdc54287b10d8e1ea43cc831700ea0f5401687e10f6a170485b84790fea1fa43dd87ee80eb004c85587e30fee2a143d4879901221fb423587ef00ea1fd425d82f1015a0fcc20284950fd501d600987e30fee11ac3f780910fda01d423987b480eb414c016407187de00b202ac01310a61b5c414401380aa004c0118301041613dc00f818b0496082202ac07500e2004c06d8023003e06d4180866106463c8427b817300ba1bf410d8df5202a038c7db8ed900aa163c03982030d1e019c086822b1bd1038e00980db00e2008c0da83010646017410d8df500aa3b64289810d0405034e180829f0506034c1148b4d1eea05ea009c0130fc901c60098071015f01043f2407180260e5c3f18305005a0f5403884e306221fd410a84bb05d60602038c013060a00b407187e4802701c41058013024a02bc7f9820102d206f410984bd08e60f541d487f48427004c1008169024a02bc11b84730fe215bc0e884d3082a0b4430281da83a311e444c416980e2082c0098169097a11cc3c283d514c105a60098071052602bc10581251fe611cc1ea8a610f1a0af438f87990d361592038c20b002604940578ff3040201c40de816588e60f541094071815e082c00981251fe611cc1ea878d0d36084a009c0af041613dc0c581690cce004c1ea8340802705a41cb87b509c612ec17280af02ca0ffc27d87650ed61e64363866d0cde004c2fb858f005a11ac27184f7044a1fbc3f381d100e208b20b2c46b09c608943f787e30f9a05941f9840500de1faa0b4c7f500eb082c34d8513110606f43c64071836e01c403a40af872e082c0b4802d198602bc25d83a98f6a16943f043a589c608920b4c1690416007c1838dc90fe2138c1258225015f05a405787f48497056c66142258dae1fb20b4c20b0412007c0168cc3044a0e5c125816909760d0423c82930a86230a0b4c341118e1bdc14981688497082c34d824b07490e9e1638dfc874b220c3c6439784161fa21c2c217100908960f9801f005902161ff87fb09ca0214413420b841608943da420b841618d21c1c02d0f690d0601686f0866f036c3dc433389c6139c446432f89ae41ca18ec49307d507f60fe8fdc860b16ec43641c38f321b7c17b872102aa163c03c81c28607234c59f88cc85e7274c46e416585d2059425e869080a718bc3ac80528423084411d40d3853e034a170c4c11e750a6e154829a85ab0b9416a42318a3208c211ac161063905260a483dc8083049402040bb817608d20dbc08b036d08060928608821b080408640ef892e03ba15fc1490e51099e276855883070fcc27d87650dbe1e640c1402d805a1f820c1c4df030500c63fa83fb04cd00b60168031044b082c15f4031805a0b9c3dd87f50b821e5c6ea90ab006201a40168e05058a0c6c17387bb0fea1fac23887f114621f9c2e087971baa3e8c3fb41b38f760b9a08bc0790dde1f8a016c7e90fc20bcc15f81b305c2089483e87a30d8e00b415d814101c20b9a016c117005a1f9a179c2251f0e0b9e3f784770a590b8601187e485af038420a81fd0ea106ce0d987ec85ab0c3c83242ad8882217a14dc3230c62399a0d9c1b30fc107161e6843883671fa4112802305ce1f9410b82ad04461f8c18881b305361fd425d85c10b261bbc3cf8f5b00f21c0c0e28fdd164a297c1208fe514d10ab614d87f50976085c11283ff1fae00943fb85b1055a3f7422c82bf8fe211c429642ad8fde11ac2b787f0853708947108fcd01a20542137c6eb1d9d08e62db8462844b1fa43e682250471099e2d187ec8473059413342258fc21f340b284bd044a0c4c3e6816504721fda087c10f0c05099e25e84e504fe3fc4845423988821a543fa81bd0fc508460a58210845b18c40ca4225842e393c19740f991b611c447040b781f2052405b41958556065418f82390031084e3ff84411079084626984b3074a08ea0fec0e109ae2da421c8611108907c6241885283bf30242248d9083a303941ab843c81970b940654169842e0ea20abc6df0b0d037e4cd8dcb0025032e1468724805b0a3418783ae8047008c0168cc30196286c0ab81d118423ee481d8af501be0acc0f881fd1379055e065802309f230847e7802d09ee1abc2d6840d028a36d2065c02d210e008a03bc7df02ca20fa016c02d129e16ea012c2f5004900b61e190ab0fc200b42e087971baa253c018c7e3150a1fda016c2ad0fea268430786a903464302011c0db005a12d4011900900ed008e01684b7097a12d401180a709c61f8c06d803100ef421461082e08063144401880cb01be0e14207822d00f205a403b88f28197224c2f7889e8063223c11688c2805b008c05387e30fc2032c018846b02ae008c05384710062032c3f187e10366138c06d80e70c2a) (ReplayFast.packedGroup 6 0x1344221818d00ba12442d68767010a083c0d180771b6602940ff82c5037e0a0411881970c7a190c2a5407789d608342d880a706261a243d4879905ca051403b8fd310a1029e41b846d1075024601b88fc810b13443b3898b1b663b64162806f169d01de51d866f098a213203ac40b03fa1284786406f943e267202fc2a702a10106353812a802b00b46f180150fc9008e616866c802b010419380150cce08dc01180e1005a093c5a78e4100f241fc111805f11aa22e406585931196015418185ad0052090c0ea405f81c22d3c03c824f1c820bc43fb87e109d61a92011c041002a00b4127802311aa09bc4674023802a00b4127802280ab03845a782ab021e044c0a04041808200543f487e3095a05e4011c7ef00461fda020c013002a23dc46884ad110e242c48b80239fb228ea00ac7f50fc600540168039061633041938022807300b412787f680471a9c7c690610dba05ac09d40158fd200e400a80550fe9005600987e90072008c48a84db1d46034471784ad0d02110c354865f028e27b47c680150bda107a01cc7e9005a00e43fa402d80261fca011c0410046221c48c802d00ab1aac7e58ee28047004c011804111f6141c02a404180be01bc020805e80df221c48c405f8026008c02a8a0f11f5015600988f68083221c01680398d5600c60348e6a805b004c42e402392ae093c4ac4013804600c400981670f69008e0188013064e13dc01c818a803f18dc7334013802600c402a8022802700b4011814d006213dc0c5801313061f8a009c02300261fdc016801f0fe2138c02082f7132241e43d487ed08e21fac0188023029a13dc0c582b900821e6436885f7005a007c3f884bd08d61fbc54c8221017e070a020c023008200c402ac14d02c5010601680411306008c018814d210d010602081b30fe9010641e880f005a007c3f880411072057c5a440418062004c011814d00ee00b400f87f109c60fda011c0410046058c0184023804608f402a40238082008c02a805f0402372471781170fc1017e2dd801310d60e0c00f8dc906661fb4053907905e21ee202ac041198600c2020c7cd007300b472082e6804705ec3e687f5008200e402a87f1003e0bfc11e80231f9a02fc710807909ce1f943f187b50fce1f844c8828f044e0bb438087a90b1e1c1c123854680ab00e402a8dc900460bfc3f287b5095e1f9a02ac2010f6901060188cc3005a390407140398c5a00b2018c0390cce00c401180db00ea1b6c27b801f0602004c3578677012100e60208031004600e41ec87f4807312f401880db007201540bd81690fce1cd43f640558062036c01180750db61fa201cc0750062008c0da80db0db60c0400984f700721abc5008a030b51010602087cc8073197c0a480d2806300e402f866700620cdc32c8084807302b402f8055006201d40168169003e0bec10e84e30072383c07c876500de0bca056c0ad015e00e202fc03111ca01543dd80ad015e017a056c031015902be25e80310d16207202fc0550062010445587bb0062010402a805f10c6080423e84730c1a229481388a880bf010401888a3002622b402a802d02be1c6445340558062237c018847908d605a419b4039806201044484031818a00e4057805500be00c482184e701920f543f89043097a055c3e187b707f61ebc3df40c9897a110c23987c501be1f0a018c7c908e611e423e83d50fe2215c42480311011031601c80af02ca01043d9847307aa11043e7405f807202bc02a80c50402139c02f4055807202bc064805501ba010400986210f9611cc23e87f107f6212a057c039015e03ac0b48471005a1fd43f5806f012103ae01c87f5074a05a2037c4d3097a05a4271806e81bf134c037c34f030601ba057c02d007201d402a898302ca12ec020868b0fad00e60578038819308040534039807205ec3f4831301e2037c1ea87f101d612f416980c905b202fc0c040eb8fd205ec01c80f105ca139c02080eb0a5d03c60b480df8b2a037a01cc17b01e2043401c84bd06260b4c3da40c9897a0c4c169811f0f8603240c0c7450795047e0ee83d48073043403a831f0082047c26a860d03021fc433d8637082a00e416c418188e61ef208fc3a30f790436078817b0b2a00b41558309023e0432078c075063e01040c081690fe207cc26c8637032a105416c860d0073409c86281db00723e2c0788f2d0d19065602081d1008221820c0c04108e61ecc2358041005a0aac3ed8309023f13543068e990b12166c3158417023d0596020889c823f194c2be811e81d70a4c3af40df81be01043ea405580820152057c61300e9015600987de808301040578054815b004c4734041808201540b28181088602b4075801300aa08040c083ff00820c9c09284f710fa15143599026830306543f840eb80aa03ac02081658e3a0cb2075c05500261432020c0eb008101c63dd87f48083010402a866702c90106020818111f201c402a81bd0fe212bc47441818302010602081950fe223e40dec30b082a015410084db085906562398054808323e402a8125008241042ce822f133a01d20c0c07111d223cc1ff85b3096e0c52038c07101d708f403a40dd80262462038c01311f5017e36b887280ab1ed40a38075005a05a44c18055030205ec3f483130fca1fd46e4845b09761f9c30f827f0d0d015602a818102d2)) (q (ReplayFast.packedGroup 6 0x3c3a029c02d0dc209e435080530c5e3eb46b08bcf02b604a402c8e5d0c9e0b742e240ef87e2123c1f6407f988e074c6254053805a13cc31786a1023203e43a4858303e6140403f805301dd07ce31786a101f21d242c190cf081503e631786a107920b3416182b101f206a412a41e388f61faa0eec41506423cac088821080bf02c402f41db9dc600b20eac449088e2f7a0e8cda7180a119422587f0838b101c01641c397ba112c69141bd97fe112c6cd41b3898219a4215417d81661ab42c18139056e05f47e186bf01e506562c887f482fb1ddc087811c82b713bc0ad41638b5a01f40a28af681a303440be819502c5069e7708f10832b05f42e985d91a65016e2b8805b09de0dd20c3c1750fd105de0c3819502ed065e20087ea832b177c1b4418b831630ec63685df18ed062e0c585d90bb630da0c5cc390bba31aa0c3cc390e7a31aa0c1c135143e2de20c0c3630fd505ee1a287ea82f301e429c4177986e174c61e407f8932431a03ec07d0fd900f6353860d209601fc85f803d0a1105d60b087cc82d30d6c119835882cf0ba434c87210bee163c3a08a53017e37ac124416596a2328a0b1cd2f0b9e34c2053c55b014d057e09a8c4482b71cdc282411f898a047a0abc29d0d9502162778084815f02bc59d4151977e04bc626413b826e04b45f64131887e02d4793908c81631264058412b8722355a091c4470892303a08fc5910775045e24d8e92822b04a4788407780ee195a089c4f10869043e17e8662821b105420e80f6820f185485c40f985621952078cd9f0bb6365a075c59305ea0c3c10b82911eb5038e35686cc817702ec25940e195d604d458640df843e1f8a06ec3d70946048206dc5152045034e0a289f300590346083817d0bae177c6dd40cb873a102a064c39b1d85031609a8012815f0f9463240a784d617a40bb862300021e3c3898ed2814b1124631401380261cca048c013090102260098484806f004c23f40218d4e341a00fc4ef1b41002670c821b014e002405282c5076a0aa40258069003d002610d80a70012102c70c809101120084217835b014a0b140c6831f0f8e190c00980370a12213a048c0a71c32086c05282c50122079414d8e4a8123029c70c821b0012102c1da8c1303c6397c2a4809080433864053821b02ea078c0c682750a6e0aa40104009814e386410d80a5058a063418f80af0112078c0d382810c7e160c3218008815f086c0c68793015e0ed470c80a7043602945b3852d018a1faa057c0a71c32086c052830705f60b140da8df5076a06340e081eb04c202bc0ba80c906ee0ff46098e5f034a3bd449680cb024a0a8419482970e221c1410c40cb8f6a3c3c0988b9f175a0dec5d340c98a5a3924062c2c500c2069400fc18d1dea0c7c00f8e74815f086c40640a798360ed2052c1b520b23802050c4ef0911022629b8274810b133c353850080ef099482286988083133c020406f89a22a4202fcf490ed20db202bc0570d6900961a78b890ce610da011c085002a1fc401284ef09a23c441f9824f00be01d4011806f007212243bc807680df009426880150fe23c441f9824f00ea017c011808509de102c037808900ef3f5c03b4089872642c2042c0150fe200942688f1107e6093c02f8075104e217c10b831309de3ddc2e18145051a12243bc8832804b004c02f885b002a1fc4012884f007221542608075100e209410b859320ba1e8c36382d5106201a43bc40258026017c42d8075100e00543f88013098a085c7ea84b107f2009442e84571031017e00980150fe201d426e805f048a21744038fcd01a200543f884dd048a38840a880131faa213a01cc0e11e5210540ad8fdd20660b140448039027a3f1c11d864109e901be03a80150fe2051c794815b1fba29941a982cb0782028202fc35f030e1a6c2188f7880ab136c0478019074e057201cc4d701c210547ee83490e9e1a4c0a08115011d00ce1e68b868063085440d4015802600546f187f2802b00543f24023904e20a47eb87fa802b00b400a8fbf005a093c02a80230dba142425080311b923f2c019806f014e017a019c4d101c207147ee4031805a00c4011c055005a093c26886a70072372404280e11fba02b42fb864b028203f4026808f0cd602bc01187f506e60292011c02d049e015435380391b9202140ad82e31fba134407080ad0bee192c0a0804d011e1064165814708720f1427080af00663b6422183cd010219ac07e86490c7a23e447482270c3e266c01182730f56122c11f87eb0d8211441c08bb0815f23ec234891911da0a344fc880a815b3d2421e84a1079a140a042c02d007237243538055049e017c04280a79b921fd403480a501961fac2368384814b1ff41a3882c810b00b412780550d4e00e46e4806f80be20ac616875280bf23ec03b891880730aec01686a700aa110c03a8069014a00e402f87f5010a02fc0374085810a2d3a037c06f051a032c170838480df20bc236882c80bf017c03787971baa266c4a0846d128502960708fdd010b40ec5a7814115ea048a03bc83510b2202c146830f0d3901d6016805d092101be828863880bf2534236895480ab00b402a80150886017a004c0090fd501560168031005a01bc02a806900e901be0168015088601dc02fc05f169e3304162806e80ef00b403485b900721a9c1558015063e) (ReplayFast.packedGroup 6 0x1ae5db84491889012e127802c806b00b418381b509a2057460d8203064600b403d830709a2057460d8207010a372401a8cd9202a0694016830709a20574046808700ea3724198807b0186012c01a80fb00d638fc2c1828081f701843f888850816053a042c0510d6901ee01680c3009601d426884ef00f600ac08684610dda3c4203dc02d060e3bfa025c02d00ea0c1c2688257201900d603a8035021200b402085691fd601d41b5871b0e1601ea01ac02d0096010401a807a809700b47fa8feb00ea012c3854035805a13441838075018609a47f580351fea0214020857d0436146c2a686a70cbe070407d865508160694030874b0e5e3b640e184ef057d070e3f8811d0386048c18681ef0a563fe43b8876f0dd2172412e8a4f19ea05262258bd6810b00b4020857d04363d04353808503f61fc408e8731045a01ec07d81230bbe077a061c02d00ea030c0a48feb2081065e0cb87ec83c31b8c016414f8112077a097c1811a35047e09b8bba81c31614014838d0131030e6e48008814715040f0407b843640aa038c41d0e4d010e17b8aa10f3e1dfc39f87970e8637542c8865b098e050c1d083f90b6613b408f8e0904ce38941448f3f0eae17841f5807b0402113402180a30d9e089a00fc01f0fce00b406186ad0a120fcc7d687f1067e1eec0a687ed054a331471a820f05c60bec06980711dee202c0f880e107421ed433885f7048901c603880c281c3026c2d681f101c204bc0be821c8187007c3f382b9005a1ab40618fc1048a09947f280d30546053404d8c81029e2c7a151c0c3063200b47de82c514621fc4356826505c63f0412285f7194204643f682ad09d61fd483c80de81870ae40a680f501b200b43568e3505fe0bec06985ad1769007e01686ad018639ac1518fad0fe2007c15780690f690abe3fb84af0fc9007e0168da10942132c157801f1651030e3f780c30573007415782f9054600b43568ddf06760c6c11080d30b5a053404d85c7047201f458d42ad9016143c42f40c3818601a4153ce6f0059091615c802d19421ab40d6865681871ed406187b5005a11bc16e87f081871f9417787ed048a030c38487f50f3a3d12151c7ed005a19f41e182a30fea1f9469b8e650fc10a8e3f78187867e00b2011cde3004503b6603844b1b55038e2d98da48167061c3da403b8652356200fc01f01da0be401d80e3087e42840598ec90e2a00b2071c1e704b500ee00f802d007610fc35690c08077007c30a825a803f00b401d8e5f0996044c071894f00d2171c11c87b5003e04740a8c13b02a1007e016801f0075038e071802c81db00b46f187b5005a36f407687ef0eee09e623787f083ab3b3c2d985e6838707540e1412f95da04bc586427384e604fc1048d6c834f385c7ac8515034d09c61388279042635b2150c3290fd106560ca87ec853f34840ff8d14853b3b6472883de839b156c0e6429b89fe157a14cc3e70531057e0af8b6c852f1af4447428f844a3dda141c1450b5a2faa0aac15509861fba140ce131c2a3ed43c1427f9b5a084c6c5427984e235fa13ac2e90b41060e0c18c5084e325bc0ff8d9484c30ef4219422f84321fba116c22f12de08b20efc1df0896111c5fe41ef83de112c2238b2a83df2d742248b2c82672b944b78ae68263050485c90990875005600a87f08123084c0ff8d8080af0aec3da404980ae01240558091005a1fc4050808987f21fb202bc0490886020405580910112327c1ca805681130244223844919522f1c04485831df90226048806908923c8c5e3404981220e741c983991946327c64e8049193603145be8089088e11240f78ca91dfa2f1a044c091073a328c1cc8c9d0726327c2a88eab0122012464d87731ca609c4044404982662df40488393193e04c40f780910726327c0cf8c8b00920e746518551044e1cec3ba83991d5632720f7c443089207ba099c09100d21ed40998c1c826302441c98c9f026209841ce8ca30aa2067c645804919b6089a0f7c2db178d04c6223844903de32a2048c131193e084c6518cab0122193464d40918262327c1098ca31956190c65481a1191609ac3958131193e084c65181ff193a32ac3218ca9088e032421086f91ca60244138c137183904c67ac81310156073c6538563194625bc64e83f50b9a3292118c5151eb104c609f81fd193a0dc4651405780ae04c20f7c277178d07360e682711ed104ae0f784490255074611881d084e7362c0ff8d7884df101c750426585f60a8a0b1c09b02c5095612a8c6303fe315a0b4c02f02d10956109896f18a5092e6b08129893204a46728726822b112c5de40cd849213bc08a80cd072602c2124c4ef0a1214141c98f9c822b13bc08a4247805e08ec1ac42458bf21fd2121c243041207fc6bd42439ae204fc6c7423b8996381a119cccb03fe32f208ac46109323e146b0400789de02c40038114846311242238c14845f344c0ff8d1a845b084c68740a5814a2ef2115cd4703fe3552044c377011108a61bb834a806f0ddc01b422786ee0d92112c3fd0fd5087623a87ea843311b43f5421387021faa105c37f0fd508261be87ea84030dec3f541ff86f21faa0fec3890fd506f62bb87ea82cb15d43f54123824606f2098ccdd02c902ce059813081a7163c06941f380720b5a0e9c4550be1032629d80c8803b007401640f993c6)))) (q (q (q (ReplayFast.packedGroup 6 0x419a053c06905e20ca4082406783860174034807d00a60b34074800501aa0aec1f9877900c633947968f590ca6147428a80a70c360a74080801903260b8c17884530282019c0d8820f0fee04164b781d481bf070c020805500ba01a40bd801b00fa014c16680e9000a035415d877900c603046728f2d1eb2194c053851d0a2a0a7430d81010032064c17182f108a63db42348275028201e405f80670362083c195871f0dbe055414b87de814f070c07483bf0bfe00640a582e30836114c06d814120ce37dc76a825080ab006c03e82cd008203a415d80690ef2017403180750d26015414e80db1eb2029c060c2091a9d029e02287e9013701d4011828d0ff901161278075008a1fea001c05d008201a400d807d059a03a400280d507560aec031800300ea093c3498055011e006414e806d0dfe419c83680db1eb234fc65c8b111ae207f40b78241008b008c40e400380ba0104034801b038603a400280d502ba0aec03181250136050402280a719ca3cb40338002814f35ac2328d0f0bb6175413889b11add019e0e186531fde094c05b4045838605740ce81a3000618f46728d711a7e35ac5fa8cf1197209040604003800a070c22184651fde285c7ac80b70a9a08dc0018bf719e636040338d42800706f40018d451a9233b45f180450b660f82001c0a700062f2c0338c8e814f33d46c28bf90b6e3aa2001c00304d609b45eb4003852a1c3c38686e90daa05c400080031f22042c5eb409b80ba0104034817b00360b340e1800501aa0aec031812502720814171841b08aa114c3298d7304aa34fc6b58b9d014e06740d18cf1013632e2053cb9d1ad634fc68783290bb6175408282711ade32e41e7906706a2406a020c04102f5026e13582c080fb0aec166806900ba070c15f80bb03f6088406f821b0caa0674074863302a6097c50b85ad00fa05146828b5f03ea36ea03ec09b0b5a01f409980a703ea1734582415380d2070c15c82210b5a051413840d5838610540fc80d50421029e4b78b1280cf01147c8404180d2102a00dcc2500ce006c0d681fb035e06a403487790082099c053813904b6054c411876d1075054e21182e6814f119416c86430932086a033c01b035e01a4612804104ce054c11540418c7e19240ad401b803618fc3248c2502b5006e00d8c251ae1006e00d81bf035a163c03381a1035e06a40bd806900ba070c221864300820a6c0e68c25014d07362218d3f19da352422985e9039a2f8a00dc5810afa06840d781a902f601a402e8063037e006c6128d3e837f05ec0348147843603a4205401b8036070c22181470c8601042ff801902960a6c20d8521037e073c053ccb919e2029c6b9417b82f6070c0a7806901f6045c05182d7032e06546bc417b822e028c16b81ef02f61fb2173c425175108264b78d3e83fb07f46b585311b3107f629485271ae104fe09f81fd05cd04fe1768209027e35aa176c2ed1aed0bce4b78d9c85e323e441f87d710563e943ff42ef842634fa0bdc06902f61fba176c1ff1b110b9e109896f1ad10946192825085c703a40a58dfe848710540fc40a3848a028c09c80fb01d2079405881c304861182051c18f014618f412280e901f607940e180b108be090e0348f588147028c15d824501d203ec12d81730b59028e0e1818f0162028c3218c2508bd082e2138423069a2e8c5c980a71701028e0f7824501f603a483a82bb0282028c17187ef0ca6121c121842708462e745cf820b17410b8e15d8141048a03a40f780a301f60e7c22e86531c463f8a11dc23b03fa084c6c6423b9b2e08246d7407185b6105409c823a805b01c40164023804600b20d3c1a700590b76597802c85370a6c0164249849200b20b4c16900590336066802c825304a4016424b849600b216dd0c900590b66393802c84df09bc016423b847600b2123c247005907e60fc802c8227044c0164131826200b202dc05b005905f60be802c81430284016405f80be00b2083c1070059001e003802c85af2bec01642d5887600b2169c3350059056e0ad802c83130624016403d807a00b2168ccc50059043e087802c81bb037401640b1816200b208bc11700590b3616e802c80df01bc01640ad815a00b2010c02100590b2e7e8802c85931bec01642bf8af200b215ec6dd00590ae62b3802c855f2f3c01642ad891200b2151c3d700590a261b6802c85030e2c0164119823200b204bc097005905ae0b5802c84d30b240164267893a00b2132cdbd005909766d0802c84af42ec016424f9bc600b2122cf110059086e6b0802c840f3eb401642039cd600b20fdcca1005907c65a7802c83df3c4c0164121824200b20f0ce950059070e277802c8383132c01641b589e200b20cfc6a700590646350802c831f1424016415d8a0a00b20a7c5030059051e27f802c821313f401640fb899e00b2074c4cd005903860618c6103fa318a061c209042631aa05dc6ad0059024e10787e112c21f92043cf89005901ee3f8807388de1fba020ce5d1ef900d601686e3005a00d40c8818d00f6021c03980bb0c76147c3c48041060e024c0cd892a817700b418384d1028e198427880bb01d101ce01a830703c201cc0cd9014810f00b40618035032201040c783070342066c329874b202a14fc04380930b4e147c07090668187067c01a408d9dfe00b201ac21b0069) (ReplayFast.packedGroup 6 0x646fe809f00d604c438b85b1030213a42ae80ee80d7298409785c70426391468e405580aa0772023c1c1130e057201bc1a91f6d009601280a9024a026c5b1802b014600dc221806b0dda02aa01bcbb701620e741c98c49188a011c2a880368147026c5db8025015211bc058839d07320e4c6248c43188a011c2a882270e761dd4755409b814609e404d87ee814704b404d80a9016e2f9c1c9824908ca0e645f187ef084618f405140b7804a022201bc2270e72394c01b40ab976e01ac2258c250a6602aa04dc025016e04b404d808917cd026e054839305b602fc3f8812b021202dc1cc81c1004a0974010863d086e106409681c1024a026c030827b050502fe05b812d17e502de01280a901620e4c03582db0fe102c60448c46804b02a405081c500f60d3c3f88025176e01ac2258c25015715b400840258152028413482ad094601ec07481c509420094151834f050206d40968be701562f6c0ec80db0c922f4a055c5df0bae2fa46498bec80f702a4050807a81530494031c21d03c61fc403187ee814f3b4c0a440a3825a2fba04dc0b3176d022e01b8e29045101261798d74807f0fcc0c7402f805e012401f80e9048a1fc40d3822518c2030c22382dd002100fe024802f007e0d6c28a81ef050e1fc40588247032e27d44454049805e063c0cf808b007e19fc77881970092065413f408b831e02c401780e9048a069c3f8808b05ba032432482d513ea026611281de81170abc0c780e9048a01043f8802f034e02641aa823b0b8e07ac3da87f7030208946c4816505763534045863d15aa36445d3861f058202ac0cd81a319f234640f6818481170aec6a6805d01d2053c4c382af031e171c0f5824501620b543298d8f027238f444289b117fa3d4c0c68c1b011633e40bf8ea90482020204cc2af06ba384c020823a812f1e0404c81f081231f7c30f87d480f306040714071803e1fb42c887dc80db278c75d403380660302033c067088e11245fc40678b962fd2031c1c303820b7a024c1ef1c2d011602081811b4901062d987f6805b08543f1400f80060d840e180e9055a003c20a834905b6025c00280548053007c3e6400f808202ec020802d0ef2000c1b082cd001e0b642328f850822190c0a080bf005201d4022803301361ffc0ff8066806701c40ff8d428053003c001836100823e140a0802b017e00b423282d90952001c0948053059a00140e180b7046e18f430e840b07e61fbc3fb85b31c121eb43bf80290b1e084c2f040299c121ea436f83f31eda01e401488f90982268c44940298052085c049402984263832007c2cd005a000c1b0800f0146045c13982d70329003e0e18049008200cc02987f7044a1fbc09e802d00060d842058029001e190c0dc858f0fd2018c147400f8fde04f409c802d0006003c05340638b661fa41948ecf00e21e92007c02d0082012401981c30fde102c014813d0272000c1b0905b00a60b340028779001e083c06a80630372194c83381d71be9018e00183610386416c31980550e9a1aea007c40b022201340018361000a08b400780630031003e09c8003024a003c02a819d034602a40484029827a013409c8053059a00143bc800306c2110c09280291db2081402a81b700da192404880a701aa08b40d1819d0151035619482f08153084c0ff836104662e84679823f0da5029e03881e9172d01c61b0820105dd01b632981a1035a06a403682f1042e1f82036c20b053d0126088804d027206240f8808f081501060a3818e8067000c1b0802d04aa04e432485610fdd00b615d803f01d2070c12283bd000a17fc017802d00ba0062016c0030ef20d0c01780c9007e3d741ae8b611bba03a41228033077a0014020802d0426000c1b0805505b210440a080bf0c3a03a40e18523059a014c7098049016e01d40228067100a1ffc3fe880901360b82033c06700890126036800301d209141d58125046e3a6c6fe80a903d601246af8dbb19c2303458b855502de3aa40e38d05033a34ba024c0711966338c5e885550ba23aa4024819d192901c61f980710392164c706891880e305b437385c9148205bc58c8b030ba2067458440558386081422a82e2805b00bc0164041807e03a40e1801b81760572001c1c3000603a40ae80bb0035000e001806900c60d6c1ac823100e1006e001806900ba400c02a80c90576006c020405583de081c20a840b077a0b22020c00300d21de402e8063038600fc1ae8b6101d214541228033077a00142ff8019032606ec111819880370aec166805d0006400c1a180690386394402080070496050400d829b017e07cc022841100aa019e011883b11f217e42c981b280ab01d43f0404185760174001900300d2018c0e1813902d203a4122815d053610540e9802d81923774329401b838602a40f5805d1ca2018c15d80530006400c03481250252001c125814107ea0a6c56a8005082a02dc064835d046e194c7098ce5005a067400d80f10baa17446ca402d808205940168d5118023aa467e404199f6365c6a7908f17fd00b60b285cd1aa633fc7548c028037347c68d85cd1a39000e02a800300ba0104034817b003601f402982cd038603a400280d507e61de403180df00ce095482d87f7014e0404319874d053a06dc0c98205005904060e1905b01d20aec32984650222064c054829d1bee)) (q (ReplayFast.packedGroup 6 0x6d43fb80011d9e1ea43cc875d0fc2132436f87e50566059a008cecf0f521e6436885f70e42163c3ae831305d2373c55b8092801b070c3f88a3b0fea067c13482188003004c00080110386125c2508533001a10dc325802e8023005c000801300b61ed40e184a3092e128470b8533072615b45e9843708722ca428d860d143e0a14008826f01ba0f4481881d9036100460e18010802f3094009400d838601e2000c013001a00040e18e17184a14cc1c9856d0f290006006801300b61ed40e1800100de035c126811b1c2e3094299839300a215b42d7828500230224031803e8003003400e801300b61ed40e187f1016600044f1811d00b2046c7448cbf12ee027402783750586146c2bd83931fb6055c0d1902d0315000611b805b0386385c6128533072615b45e9818f00221534325811516c602ac12980f30d6e02042958ff90ee21dbc37485c902e2000401380a6801b004c3da81c3002e003405980f5004a2d8c70b83930c96063a012c0170026070c08e80591d1232fc1ba851d0a2a15ec30d819f05521952006c00d011a0b1c161849702b21e0400b801300b6070c70b8c25010a0e4c60d818f041a088c167400d802e004c0e1800d06ea0dbc28e85150c36067c01d40178026070c00b8257004a003477983751c720dbc28a851b0af6194c327872d0212017423383b0804b004c0e18497094202340ac82c5004a02f470b8c250a660e4c028808f0ada017432940258026070c012401780261ed40e180b301ea005c012c11d1d120ce465f401783862d8c70b8c25010a0e4c0d58176802700940e187f1002600ac012801303861fc400b818f0c7a15aa00bc045004a004c3da81c30fe206d4024818f0ad6222c322864316c60294032801701ee02d42e9815102d6267444240178092063c00981c30fe200942b58643008a19143da8b6300ca222c04480610b5e03cc00b86b7016a294c04a828913620132024c0250026070c3f8818f0ad6190c0704045804a004c0e187f1008a12842b5888b031e18f43218089204a0382022c0250026070c3f8802b82120112012c0130386047402483f3004a042401587b480db070c25081f9073201b2024c07d00e2070c4f180130f6a01fc30a8f0f009101fe0e184a1143e0b5203ec0710386278c00987b5013a01f4024c1c3023a1bcc154815f00fe012409a83e5166901261f2804880ff2dbc09a8c4680fb070c08e801302121ed4154802a80e3020c03e81c500e101f6009807d0106070c2c1839f023a0aa450f89e30f6a125c3cd884300fe04d45b78b710bb22dca041c1c300d901f60e181cb0386128450f8e3b00e100ae0e18182804b09dc0e187f10022111c0e187f118c204241b3401381660094084802b038a01c43da812d002501c60e1849713c6287c6f78017012d009605981c30fe2063c012828b0c8a01c40ef807985520472012c0b30f6a04dc0e18071004a287c5ca4071811237243f481b50fee1af43f040338ae600ca035c207005e01143f8406780ae195a026c04d1325018e07f87f080bb015c044805d0fe2018c03081ab010a00bc1ba819f03ca0342031c1df0c8a186202ec0cd00af0aec031805680ab0e842a9404d853202ba024cb27164500fe08f8be6805f00bc01dc393031d00be01d820301d20574015c1c30395006601b87b4802700fc6058049182201341cc839317f6301c2a8801317aa009c00c8387182d006601f8c0b009a0e645fd801317aa009c0248c110726301c294801916ca10940628bf30116111c3208c18803300643da802b00262f54026803f18160e4c603839917f6012460880270aa214a475580cf0ee208dc718802f04f208a2009c0130f6a06945f981371785004e01f8c0b009a0e645fd80491822049400c8012809b00fc2058c0a809300fc0658c0a8027004c5b240418b6202cc0f08040808f08bc3f8401b81d2006a017c10d05b1006609c8002800f011c07281c300a9000e034800706c2000c70b4007800e102c00780370fe200ec1f98191057600bc2b986490c8607442b5812b0fee00cc0248019045d01260d488d904820c32019c32903a900be15d8141000e102c00787f1005e048c3298ad512de019a017c2bb028200ec003840b001e04241f9802f0816003c3f8800504321fbc02e900304c100be31e861d0576064401b87f1024a00cc12a80410fee13a40c08e090f561eb436086c307d6124c2288219054208b4706819d12de33c46b880830346090465c4007807604940038643005e04fa003c00701321fc201dc069009a1fc470b803b008b31a42248bc28077080c074815d036a01ac0268e17006e1fc40c08049008a221469282ab00761fa2024c04d1c2e1fc40c081ad0576195c0a08ad5009101ae0268e170fe20604076404d8006086c1b0838e806f07ec01b8015056a02ec0ed804d03c23e5408983c3030e073c0d680e90cae01c483a81e700d209c2026c04d043e07ea026c7f7006e171c05d87f1002a1f3400f82691c2e01e201bc0370176051c0ed4037814200dc00782b5009a02ec32b81e700f9013600183610386070420a820702060b6c09c8f00808f070c121835700a900de06581da803301a407381c104fa207c1ab8037008e064405d82b3130e3edc30a8685020e3a040a0814f034605cc4c28259015a02e420887f1197e187407e804d07e6) (ReplayFast.packedGroup 4 0x1f0c3dc8ecf0f521e641668a3b0f91005e3fb802f0032372476787a90dbe1e643e6801d002e1fd2017c001003203a40a783f3005d00ce3f286c90fc100be00e87f51fae1f82015c7e505ca1a0a014cdc902e9009e00082ad008d00960c08ecf0b661eb436180ee803f03a4043401b844a060418e84508033002c3f4400d8e8e003200bc2b10992059a009c7e906261fda005c001001602ec16982bd0051002e153801b000300040098037036a002c11c823d0081002e0e180010032005c01b811d0026002c15b813a802f000400981db0176002c0e18019006e0a9408786cd008204ec07c813700da03645cc400b82d60004005821f05a1002e00080bb0032005c00582690439002e0e181b5110a00040b580bb1b7e00947098017003e034c7b0809100150096000816b063606d470a84a7094a099417e80bb021e3ec419e8c7f03ed005e0e187f08027070c3f88001003208740098109002e01ac000803702fa01b200bc00100e60062009c1db000100360a184c70742015422287548003070c00080150f9a00040da87f70fd23b3c00987f5003a1f940cf87a90f3201a4101803d001a1fba009c1b50fee1fa40008ecf0f521e6436f82e90086132439086d10fda163c2fb8011002628ec3f780dd00be0aec112810900ee00cc03340138fd2))) (q (q (ReplayFast.packedGroup 3 0x375436380070faa0c3c14880c701d60cac3e9888f042a1f440bc8674800f0464003400f80961fdc3fa80030a6a1fb2002c0050fc5001e76787de800b000c00487e68007007c3fb801500320c9c0078017000602cc00840038002003c09087f7001e006400b8ecf0f5a1dfc36187ab0d821ea43cc84ed0b66001411280570fea000c07e80070fe20604012801b07d6027c30e861f091a1a642fb86530ae607546e2820f0fc6049c3f340118f9a00443fa40178002008200ac7f7001e006400a8a1b003a098c00b401d803200a401940178fc200d411c802b05261f9200ac7b500720052007c019004e1fdc03d8017001e) (ReplayFast.packedGroup 2 0x1e8c3638007029a058411a86b1000600140b140078f9a001c3fa82eb00061fb459f87a30d8e1fbc0e08327010e286c3f2801305260ebc19587e1006a00b2003c0030fda001c25586e50f462cfc36f871f02c20ba43bd8235101220cc08c800910be00c480c400780061fb425f800f0c161f7459f87970f46)) (q (ReplayFast.packedGroup 1 0xe3e680030fda1fd459f87971baa179400187ed0fea2cfc3d0800709621f8a003c0530fe2196c00187ed059616c4274800c800b000c3f687f5167e) (ReplayFast.packedGroup 0 0xb0fd2000400180fb033e0572001c0050f6a000c03a80230fc1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25110 : (runProg 6 (evenMask 217) (s25110,get4 s25110 0) p25110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have good : Claims4 f s25110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4803 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,(R (R Z6346 u64 64) u80 80),Z1193,Z1193⟩,⟨(R u56 Z2042 56),Z7365,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z269 u8 8),Z4979,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1408,Z6528,Z1408,Z1408⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z7482 u64 64) u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3211⟩,⟨⟨Z528,(R (R Z5275 u15 15) u79 79),Z528,Z528⟩,⟨(R u93 Z1531 93),(R Z6958 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),(R Z7604 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3528⟩,⟨⟨Z936,(R Z6100 u64 64),Z936,Z936⟩,⟨(R u44 Z1826 44),Z7205,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7757,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4829 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1238 84),Z6384,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2136,(R Z7401 u80 80),Z2136,Z2136⟩,(R Z3022 u60 60)⟩,⟨⟨(R u39 Z316 39),Z5089,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u124 Z1443 124),Z6582,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),Z7504,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z563 u79 79),Z5464,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1592 93),(R Z7035 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7657,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3617⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z6154,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7251,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2778,Z7789,Z2778,Z2778⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4859 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z6434,Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R (R Z7433 u64 64) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3082 124)⟩,⟨⟨Z465,(R (R Z5213 u15 15) u79 79),Z465,Z465⟩,⟨(R u29 Z1483 29),Z6654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z7527,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5653,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1658 u80 80),Z7083,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2554 113),Z7689,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩,⟨⟨Z1095,Z6212,Z1095,Z1095⟩,⟨Z1954,(R Z7305 u80 80),Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u120 120),Z7846,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4904 u15 15) u79 79),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1360,Z6474,Z1360,Z1360⟩,⟨(R Z2237 u108 108),(R Z7453 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z498,(R (R Z5241 u15 15) u79 79),Z498,Z498⟩,⟨(R u93 Z1499 93),(R Z6708 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z7552,Z2382,Z2382⟩,Z3455⟩,⟨⟨Z789,Z6030,Z789,Z789⟩,⟨Z1765,Z7165,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z7725,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩,⟨⟨Z1143,Z6274,Z1143,Z1143⟩,⟨Z1976,(R Z7342 u64 64),Z1976,Z1976⟩,(R (R u56 Z2861 56) u64 64),(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4811 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1198,Z6354,Z1198,Z1198⟩,⟨(R (R Z2078 u72 72) u103 103),Z7375,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2979⟩,⟨⟨Z282,Z5006,Z282,Z282⟩,⟨Z1412,Z6538,Z1412,Z1412⟩,⟨(R u45 Z2297 45),(R (R Z7488 u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z535 u15 15),(R (R Z5292 u15 15) u79 79),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u93 Z1535 93),Z6976,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7626 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3566⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6116,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u44 Z1835 44),Z7213,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2713 113),Z7770,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4837 u8 8) u72 72),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u93 Z1281 93),(R Z6400 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z7409 u80 80),Z2156,Z2156⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5121,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6592,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2322 109),Z7510,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u44 Z569 44),Z5532,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1623,Z7054,Z1623,Z1623⟩,⟨(R u49 Z2525 49),Z7662,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z6172,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7262,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2782 u120 120),(R Z7795 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4866 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R Z6448 u64 64),Z1341,Z1341⟩,⟨(R u44 Z2198 44),(R Z7438 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3089 124)⟩,⟨⟨Z478,(R (R Z5221 u15 15) u79 79),Z478,Z478⟩,⟨(R u93 Z1487 93),Z6668,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),Z7531,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5671,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u33 33),Z7087,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2558 113),Z7695,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨Z1108,Z6224,Z1108,Z1108⟩,⟨Z1961,Z7309,Z1961,Z1961⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4922 u15 15) u79 79),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1368,Z6481,Z1368,Z1368⟩,⟨Z2241,(R (R Z7460 u64 64) u80 80),Z2241,Z2241⟩,(R Z3179 u64 64)⟩,⟨⟨Z502,(R (R Z5247 u15 15) u79 79),Z502,Z502⟩,⟨(R u29 Z1503 29),Z6903,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7565 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3489⟩,⟨⟨Z883,Z6050,Z883,Z883⟩,⟨Z1800,(R Z7191 u80 80),Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z7733,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3763⟩,⟨⟨Z1147,Z6288,Z1147,Z1147⟩,⟨(R u39 Z1996 39),Z7347,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u49 Z2895 49),(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4816 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1203,Z6364,Z1203,Z1203⟩,⟨Z2083,(R Z7387 u64 64),Z2083,Z2083⟩,(R u124 Z2986 124)⟩,⟨⟨Z292,(R (R Z5060 u15 15) u79 79),Z292,Z292⟩,⟨Z1419,Z6550,Z1419,Z1419⟩,⟨(R u45 Z2305 45),Z7492,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3258⟩,⟨⟨Z542,(R (R Z5301 u15 15) u79 79),Z542,Z542⟩,⟨(R u29 Z1555 29),Z6992,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z7644,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3583⟩,⟨⟨(R u84 Z969 84),Z6124,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1850,Z7233,Z1850,Z1850⟩,⟨(R u56 Z2748 56),Z7774,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4844 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),Z6410,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R Z7419 u80 80),Z2179,Z2179⟩,(R u124 Z3032 124)⟩,⟨⟨(R u1 Z408 1),Z5155,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6608,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2326 109),Z7514,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3317⟩,⟨⟨Z577,Z5593,Z577,Z577⟩,⟨(R Z1631 u64 64),(R Z7069 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2530 49),Z7674,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨(R u84 Z1037 84),Z6186,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1937,Z7281,Z1937,Z1937⟩,⟨Z2787,Z7808,Z2787,Z2787⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4874 u8 8) u72 72),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1352,Z6456,Z1352,Z1352⟩,⟨Z2215,(R (R Z7443 u64 64) u80 80),Z2215,Z2215⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z486,(R (R Z5230 u15 15) u79 79),Z486,Z486⟩,⟨(R u93 Z1491 93),Z6681,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z7537,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3413⟩,⟨⟨Z694,Z5718,Z694,Z694⟩,⟨Z1750,Z7092,Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z7700,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3726⟩,⟨⟨Z1116,Z6244,Z1116,Z1116⟩,⟨Z1967,Z7314,Z1967,Z1967⟩,(R u56 Z2844 56),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4927 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,Z6496,Z1380,Z1380⟩,⟨(R u44 Z2247 44),(R Z7465 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3183⟩,⟨⟨Z506,(R (R Z5259 u15 15) u79 79),Z506,Z506⟩,⟨(R u29 Z1507 29),(R Z6934 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z7588,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3496⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6066,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7196 u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z7738,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3794⟩,⟨⟨Z1155,(R Z6300 u80 80),Z1155,Z1155⟩,⟨(R u39 Z2002 39),Z7351,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u113 Z2933 113),(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4821 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6372,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2116 109),(R Z7397 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2991⟩,⟨⟨(R Z296 u72 72),(R (R Z5066 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6570,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z7500 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3263⟩,⟨⟨(R Z559 u79 79),(R (R Z5312 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1580 93),Z7023,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z7652,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3596⟩,⟨⟨(R Z988 u81 81),Z6136,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u68 Z1857 68),Z7244,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2768,Z7784,Z2768,Z2768⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4850 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1309,Z6420,Z1309,Z1309⟩,⟨(R Z2184 u108 108),(R Z7428 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3044⟩,⟨⟨(R u65 Z447 65),(R (R Z5208 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1458 124),Z6616,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2331 45),Z7522,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3321⟩,⟨⟨(R u68 Z593 68),Z5612,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1654,(R Z7074 u80 80),Z1654,Z1654⟩,⟨(R u113 Z2550 113),(R Z7681 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3647⟩,⟨⟨(R u93 Z1077 93),Z6196,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,(R Z7298 u80 80),Z1945,Z1945⟩,⟨(R u39 Z2804 39),(R Z7816 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4888 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z6464,Z1356,Z1356⟩,⟨Z2233,(R Z7448 u80 80),Z2233,Z2233⟩,Z3105⟩,⟨⟨Z492,(R (R Z5236 u15 15) u79 79),Z492,Z492⟩,⟨(R u93 Z1495 93),(R Z6688 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z7542,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3428⟩,⟨⟨(R Z719 u80 80),Z5752,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1760 u97 97),(R Z7127 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2589 49),(R Z7704 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩,⟨⟨Z1137,Z6256,Z1137,Z1137⟩,⟨Z1972,(R Z7331 u64 64),Z1972,Z1972⟩,(R u56 Z2852 56),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z4936 u15 15) u79 79),Z247,Z247⟩,⟨Z1400,Z6512,Z1400,Z1400⟩,⟨(R u44 Z2255 44),(R Z7475 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3206⟩,⟨⟨Z510,(R (R Z5266 u15 15) u79 79),Z510,Z510⟩,⟨(R u93 Z1527 93),(R Z6944 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 Z2453 44),Z7597,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3503⟩,⟨⟨(R u84 Z924 84),Z6080,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1820 44),(R (R Z7201 u64 64) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7743,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3823⟩,⟨⟨Z1180,(R Z6330 u80 80),Z1180,Z1180⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7360,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z2965,(R (R Z4799 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4804 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1195,(R (R Z6348 u64 64) u80 80),Z1195,Z1195⟩,⟨(R u56 Z2044 56),Z7366,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z270 u8 8),Z4984,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1409,(R Z6532 u64 64),Z1409,Z1409⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7484 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R Z3232 u64 64)⟩,⟨⟨Z532,(R (R Z5276 u15 15) u79 79),Z532,Z532⟩,⟨(R u93 Z1532 93),Z6965,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7611 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3531⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6108,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u44 Z1829 44),Z7206,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7761,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4831 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6388,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2150 44),(R Z7402 u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z5116,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1445,Z6584,Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z7506,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z564 u79 79),Z5521,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1594 93),(R Z7038 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z7658,Z2522,Z2522⟩,Z3618⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z6156,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u109 Z1905 109),Z7255,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z7790 u64 64),Z2779,Z2779⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4861 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1323,Z6436,Z1323,Z1323⟩,⟨Z2189,(R Z7434 u80 80),Z2189,Z2189⟩,(R u124 Z3083 124)⟩,⟨⟨Z471,(R (R Z5215 u15 15) u79 79),Z471,Z471⟩,⟨(R u93 Z1484 93),Z6656,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z7528,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5656,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,Z7084,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7691,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩,⟨⟨Z1098,Z6214,Z1098,Z1098⟩,⟨Z1956,(R (R Z7306 u64 64) u80 80),Z1956,Z1956⟩,⟨(R Z2835 u120 120),(R Z7847 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4908,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1362,Z6476,Z1362,Z1362⟩,⟨(R Z2238 u108 108),(R Z7455 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z499,(R (R Z5242 u15 15) u79 79),Z499,Z499⟩,⟨Z1500,(R Z6712 u64 64),Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z7553,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3456⟩,⟨⟨Z790,Z6034,Z790,Z790⟩,⟨(R u39 Z1770 39),(R Z7173 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2604 113),(R Z7726 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩,⟨⟨Z1144,Z6276,Z1144,Z1144⟩,⟨(R u39 Z1983 39),Z7343,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R u56 Z2862 56) u64 64),(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4812 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1199,Z6356,Z1199,Z1199⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7376 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 Z2983 124)⟩,⟨⟨Z283,Z5011,Z283,Z283⟩,⟨Z1413,Z6540,Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z7489,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3237⟩,⟨⟨Z536,(R (R Z5293 u15 15) u79 79),Z536,Z536⟩,⟨(R u93 Z1536 93),(R Z6981 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7631 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3575⟩,⟨⟨(R Z962 u17 17),Z6118,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1845,(R Z7214 u64 64),Z1845,Z1845⟩,⟨(R u113 Z2714 113),Z7771,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4838 u8 8) u72 72),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1286 93),Z6402,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,(R (R Z7410 u64 64) u80 80),Z2161,Z2161⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5125,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u124 Z1449 124),Z6596,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),(R Z7511 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3306⟩,⟨⟨Z571,Z5544,Z571,Z571⟩,⟨(R Z1628 u64 64),Z7059,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2526 49),Z7663,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),Z6178,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1924,(R Z7264 u64 64),Z1924,Z1924⟩,⟨(R Z2783 u120 120),(R Z7796 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4867 u8 8) u72 72),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1343,Z6450,Z1343,Z1343⟩,⟨(R u44 Z2199 44),(R Z7439 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3091 124)⟩,⟨⟨Z481,(R (R Z5223 u15 15) u79 79),Z481,Z481⟩,⟨(R u93 Z1488 93),(R Z6672 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z7533,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5710,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1736 u33 33),Z7089,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2574,(R Z7696 u64 64),Z2574,Z2574⟩,Z3719⟩,⟨⟨Z1109,Z6228,Z1109,Z1109⟩,⟨Z1962,Z7310,Z1962,Z1962⟩,(R Z2839 u103 103),(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R (R Z4923 u15 15) u79 79),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1369,Z6484,Z1369,Z1369⟩,⟨(R u44 Z2243 44),(R Z7462 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3180 u64 64)⟩,⟨⟨Z503,(R (R Z5256 u15 15) u79 79),Z503,Z503⟩,⟨(R u29 Z1504 29),Z6912,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R Z7577 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3491⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6052,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1801,(R Z7192 u80 80),Z1801,Z1801⟩,⟨(R u113 Z2614 113),Z7735,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3764⟩,⟨⟨Z1148,(R Z6292 u64 64),Z1148,Z1148⟩,⟨(R u39 Z1998 39),Z7348,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2921 113),(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4817 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1205 56),Z6366,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 Z2084 45),Z7390,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2987 124)⟩,⟨⟨Z293,(R (R Z5062 u15 15) u79 79),Z293,Z293⟩,⟨Z1425,Z6556,Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z7493,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3259⟩,⟨⟨Z546,(R (R Z5302 u15 15) u79 79),Z546,Z546⟩,⟨(R u29 Z1557 29),Z6997,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7646,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3585⟩,⟨⟨(R u84 Z970 84),Z6128,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u68 Z1851 68),Z7238,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2749 56),(R Z7775 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4847 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),Z6412,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,(R Z7421 u80 80),Z2180,Z2180⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z434 65),Z5158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1455 124),Z6610,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2328 109),Z7516,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3318⟩,⟨⟨(R u44 Z578 44),Z5599,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1632 u64 64),(R Z7070 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2531 49),Z7678,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3642⟩,⟨⟨(R u29 Z1044 29),Z6188,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z7285,Z1940,Z1940⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7810,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4875 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1353,Z6458,Z1353,Z1353⟩,⟨Z2230,(R Z7444 u80 80),Z2230,Z2230⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z488,(R (R Z5233 u15 15) u79 79),Z488,Z488⟩,⟨(R u93 Z1492 93),Z6682,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),(R Z7538 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3417⟩,⟨⟨Z695,Z5723,Z695,Z695⟩,⟨Z1753,Z7093,Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z7701,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3729⟩,⟨⟨Z1117,Z6246,Z1117,Z1117⟩,⟨Z1968,Z7318,Z1968,Z1968⟩,(R u56 Z2846 56),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4928 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1383,Z6500,Z1383,Z1383⟩,⟨(R u44 Z2249 44),(R Z7466 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3195⟩,⟨⟨Z507,(R (R Z5261 u15 15) u79 79),Z507,Z507⟩,⟨(R u29 Z1508 29),(R Z6936 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z7591,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3498⟩,⟨⟨(R u84 Z920 84),Z6068,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1815 u97 97),(R Z7197 u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2628,Z7739,Z2628,Z2628⟩,Z3797⟩,⟨⟨Z1158,(R Z6310 u80 80),Z1158,Z1158⟩,⟨Z2030,(R Z7352 u64 64),Z2030,Z2030⟩,(R u113 Z2939 113),(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4824 u8 8) u72 72),Z35,Z35⟩,⟨(R u84 Z1228 84),Z6378,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2121 109),(R Z7398 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2997⟩,⟨⟨(R Z297 u72 72),(R (R Z5067 u15 15) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1440,Z6572,Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z7501,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z560 u79 79),Z5429,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1581 93),Z7027,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z7654,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z6138,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u68 Z1860 68),(R Z7247 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2769,Z7785,Z2769,Z2769⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4852 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1311,Z6426,Z1311,Z1311⟩,⟨(R Z2185 u108 108),(R Z7429 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3051⟩,⟨⟨(R u65 Z452 65),(R (R Z5210 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6624,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2332 45),Z7523,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3324⟩,⟨⟨Z594,Z5615,Z594,Z594⟩,⟨(R Z1655 u80 80),(R Z7078 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),(R Z7684 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨(R u93 Z1082 93),Z6200,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R Z7299 u80 80),Z1948,Z1948⟩,⟨(R u39 Z2807 39),Z7833,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4896 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,Z6470,Z1357,Z1357⟩,⟨Z2234,(R Z7450 u80 80),Z2234,Z2234⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z495,(R (R Z5237 u15 15) u79 79),Z495,Z495⟩,⟨(R u93 Z1496 93),Z6692,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),Z7543,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3430⟩,⟨⟨(R Z720 u80 80),Z5754,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1761 u97 97),(R Z7136 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2590 49),Z7706,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩,⟨⟨Z1138,Z6260,Z1138,Z1138⟩,⟨Z1973,Z7332,Z1973,Z1973⟩,(R u56 Z2853 56),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨Z256,Z4955,Z256,Z256⟩,⟨Z1403,Z6516,Z1403,Z1403⟩,⟨(R u44 Z2257 44),(R Z7477 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3207⟩,⟨⟨Z511,(R (R Z5267 u15 15) u79 79),Z511,Z511⟩,⟨(R u93 Z1528 93),Z6949,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2459 u64 64),Z7599,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3505⟩,⟨⟨Z926,Z6082,Z926,Z926⟩,⟨Z1821,Z7202,Z1821,Z1821⟩,⟨(R u124 Z2662 124),Z7745,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3826⟩,⟨⟨Z1181,(R Z6336 u80 80),Z1181,Z1181⟩,⟨(R u39 Z2035 39),(R Z7361 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z2967 u60 60),(R (R Z4800 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4806 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1196,Z6350,Z1196,Z1196⟩,⟨(R u56 Z2047 56),Z7367,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z273 u8 8),Z4996,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1410,Z6534,Z1410,Z1410⟩,⟨(R (R u44 Z2267 44) u60 60),(R (R Z7485 u64 64) u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z533 u15 15),(R (R Z5283 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1533 93),Z6966,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7618,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3547⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z6110 u80 80),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1830,Z7207,Z1830,Z1830⟩,⟨(R u49 Z2682 49),Z7764,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4833 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z6392,Z1254,Z1254⟩,⟨(R u44 Z2151 44),(R Z7403 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3024 u60 60)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5117,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u124 Z1446 124),Z6586,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),Z7507,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3300⟩,⟨⟨Z565,Z5522,Z565,Z565⟩,⟨(R Z1604 u79 79),Z7039,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2523 49),(R Z7659 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3619⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z6164,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u109 Z1906 109),(R Z7256 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R Z7793 u64 64),Z2780,Z2780⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4862 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,Z6440,Z1327,Z1327⟩,⟨(R u44 Z2191 44),(R Z7435 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3085 124)⟩,⟨⟨Z472,(R (R Z5216 u15 15) u79 79),Z472,Z472⟩,⟨(R u93 Z1485 93),Z6660,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),Z7529,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5666,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1723,Z7085,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7693,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3684⟩,⟨⟨Z1101,Z6216,Z1101,Z1101⟩,⟨Z1957,Z7307,Z1957,Z1957⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4909,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1363,Z6478,Z1363,Z1363⟩,⟨(R Z2239 u108 108),(R Z7457 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z500,(R (R Z5245 u15 15) u79 79),Z500,Z500⟩,⟨(R u29 Z1501 29),Z6891,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7559,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3458⟩,⟨⟨Z793,Z6046,Z793,Z793⟩,⟨(R Z1789 u33 33),(R Z7187 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2605 113),(R Z7729 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩,⟨⟨Z1145,Z6280,Z1145,Z1145⟩,⟨(R u39 Z1984 39),Z7344,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R u56 Z2864 56) u64 64),(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4814 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1200,Z6360,Z1200,Z1200⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7383,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 Z2984 124)⟩,⟨⟨Z290,Z5046,Z290,Z290⟩,⟨Z1414,Z6546,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z7490,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3242⟩,⟨⟨(R Z537 u15 15),(R (R Z5296 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1553,Z6987,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z7642 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3581⟩,⟨⟨(R u84 Z967 84),Z6120,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1847,Z7217,Z1847,Z1847⟩,⟨Z2731,Z7772,Z2731,Z2731⟩,Z3856⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4839 u8 8) u72 72),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1287 93),Z6404,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R Z7411 u80 80),Z2170,Z2170⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5126,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1451,(R Z6598 u64 64),Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z7512,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u44 Z572 44),Z5550,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1629 u64 64),Z7066,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2527 49),(R Z7666 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3637⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),Z6180,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1931,Z7266,Z1931,Z1931⟩,⟨(R Z2784 u120 120),Z7803,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4869 u8 8) u72 72),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1349,Z6452,Z1349,Z1349⟩,⟨Z2203,(R Z7440 u80 80),Z2203,Z2203⟩,(R u124 Z3096 124)⟩,⟨⟨Z483,(R (R Z5226 u15 15) u79 79),Z483,Z483⟩,⟨(R u93 Z1489 93),Z6676,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z7534,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3376⟩,⟨⟨Z671,Z5715,Z671,Z671⟩,⟨(R Z1737 u33 33),Z7090,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2575,Z7697,Z2575,Z2575⟩,Z3721⟩,⟨⟨Z1111,(R Z6232 u64 64),Z1111,Z1111⟩,⟨Z1963,Z7311,Z1963,Z1963⟩,(R u56 Z2841 56),(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨Z194,(R (R Z4924 u15 15) u79 79),Z194,Z194⟩,⟨Z1370,Z6488,Z1370,Z1370⟩,⟨(R u44 Z2244 44),(R Z7463 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R Z3181 u64 64)⟩,⟨⟨Z504,(R (R Z5257 u15 15) u79 79),Z504,Z504⟩,⟨(R u29 Z1505 29),Z6927,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7578,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3493⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6054,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7193 u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z7736,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3774⟩,⟨⟨Z1149,(R Z6294 u80 80),Z1149,Z1149⟩,⟨(R u39 Z2000 39),Z7349,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u113 Z2927 113),(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4819 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 Z1210 56),Z6368,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2110 109),Z7395,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z294 u72 72),(R (R Z5063 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6564,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2312 45),Z7495,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩,⟨⟨Z547,(R (R Z5305 u15 15) u79 79),Z547,Z547⟩,⟨(R u29 Z1566 29),(R Z7008 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z7649,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3586⟩,⟨⟨Z979,Z6130,Z979,Z979⟩,⟨(R u68 Z1854 68),Z7240,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2750 56),Z7782,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4848 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1304 u81 81),Z6416,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2182,(R (R Z7422 u64 64) u80 80),Z2182,Z2182⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z440 65),Z5163,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1456 84),Z6612,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2329,Z7520,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R u44 Z581 44),Z5601,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1650,(R Z7071 u80 80),Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z7679,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3644⟩,⟨⟨(R u93 Z1070 93),Z6192,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1942,(R Z7286 u64 64),Z1942,Z1942⟩,⟨(R u56 Z2796 56),(R Z7811 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R (R (R Z4734 u8 8) u15 15) u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4884 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1354,Z6460,Z1354,Z1354⟩,⟨Z2231,(R Z7445 u80 80),Z2231,Z2231⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z489,(R (R Z5234 u15 15) u79 79),Z489,Z489⟩,⟨(R u93 Z1493 93),Z6683,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z7540,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3422⟩,⟨⟨Z696,Z5736,Z696,Z696⟩,⟨Z1755,(R Z7094 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z7702,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3730⟩,⟨⟨Z1119,Z6248,Z1119,Z1119⟩,⟨Z1969,(R Z7319 u64 64),Z1969,Z1969⟩,(R u56 Z2847 56),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4930 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,Z6502,Z1394,Z1394⟩,⟨(R u44 Z2251 44),(R (R Z7467 u64 64) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3198⟩,⟨⟨Z508,(R (R Z5262 u15 15) u79 79),Z508,Z508⟩,⟨(R u29 Z1509 29),(R Z6938 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z7595,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3500⟩,⟨⟨(R u84 Z921 84),Z6070,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7199 u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u56 Z2634 56),(R Z7740 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3799⟩,⟨⟨Z1167,(R Z6316 u80 80),Z1167,Z1167⟩,⟨(R u39 Z2031 39),Z7353,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2942,(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4827 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1229,Z6380,Z1229,Z1229⟩,⟨(R u109 Z2122 109),(R Z7399 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R Z299 u72 72),(R (R Z5071 u15 15) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u84 Z1441 84),Z6578,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2316 109),Z7502,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3293⟩,⟨⟨(R Z561 u79 79),Z5436,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1583 93),Z7029,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z7655,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z6146,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u68 Z1863 68),Z7248,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2770,(R Z7786 u64 64),Z2770,Z2770⟩,Z3876⟩⟩,⟨⟨⟨Z88,(R (R Z4857 u8 8) u72 72),Z88,Z88⟩,⟨Z1319,Z6428,Z1319,Z1319⟩,⟨(R Z2186 u108 108),(R Z7430 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨Z455,(R (R Z5211 u15 15) u79 79),Z455,Z455⟩,⟨(R u29 Z1468 29),(R Z6626 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z7525,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3325⟩,⟨⟨(R u68 Z599 68),Z5616,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R Z1656 u80 80),(R Z7080 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),(R Z7686 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩,⟨⟨(R u93 Z1083 93),Z6202,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R Z7301 u80 80),Z1951,Z1951⟩,⟨Z2828,Z7835,Z2828,Z2828⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4897 u8 8) u72 72),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1358,Z6472,Z1358,Z1358⟩,⟨Z2235,(R Z7451 u80 80),Z2235,Z2235⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z496,(R (R Z5238 u15 15) u79 79),Z496,Z496⟩,⟨(R u93 Z1497 93),Z6696,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z7544,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3451⟩,⟨⟨(R Z721 u80 80),Z5778,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1762 u97 97),Z7143,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2591 49),(R Z7711 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3738⟩,⟨⟨Z1140,Z6264,Z1140,Z1140⟩,⟨Z1974,Z7334,Z1974,Z1974⟩,(R u56 Z2856 56),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨Z267,Z4967,Z267,Z267⟩,⟨Z1406,Z6520,Z1406,Z1406⟩,⟨(R u44 Z2260 44),(R (R Z7478 u64 64) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3208⟩,⟨⟨Z512,(R (R Z5268 u15 15) u79 79),Z512,Z512⟩,⟨(R u93 Z1529 93),Z6950,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2469,Z7600,Z2469,Z2469⟩,Z3506⟩,⟨⟨Z927,Z6090,Z927,Z927⟩,⟨(R u44 Z1823 44),Z7203,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7747 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3827⟩,⟨⟨Z1183,(R Z6341 u80 80),Z1183,Z1183⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7362,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R Z2969 u60 60),(R (R Z4801 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4808 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1197,Z6352,Z1197,Z1197⟩,⟨Z2067,(R Z7369 u64 64),Z2067,Z2067⟩,(R u124 Z2976 124)⟩,⟨⟨Z281,Z4997,Z281,Z281⟩,⟨Z1411,Z6536,Z1411,Z1411⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7486 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z534 u15 15),(R (R Z5284 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1534 93),(R Z6970 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),Z7625,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3564⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6114,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u44 Z1832 44),Z7209,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),(R Z7767 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4836 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z6396,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),(R Z7405 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5118,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1447 84),Z6588,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2321 109),Z7508,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3302 124)⟩,⟨⟨Z568,Z5526,Z568,Z568⟩,⟨Z1606,Z7042,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z7661,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩,⟨⟨(R u84 Z1030 84),(R Z6168 u64 64),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1917 109),Z7257,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2781 u120 120),Z7794,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4863 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,Z6444,Z1330,Z1330⟩,⟨(R u44 Z2197 44),(R Z7436 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3087 124)⟩,⟨⟨Z475,(R (R Z5220 u15 15) u79 79),Z475,Z475⟩,⟨(R u93 Z1486 93),Z6664,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R Z7530 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5670,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1733 u33 33),Z7086,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2557 113),Z7694,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3686⟩,⟨⟨Z1107,Z6220,Z1107,Z1107⟩,⟨Z1960,Z7308,Z1960,Z1960⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4919,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1365,Z6480,Z1365,Z1365⟩,⟨(R Z2240 u108 108),(R Z7459 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3158⟩,⟨⟨Z501,(R (R Z5246 u15 15) u79 79),Z501,Z501⟩,⟨(R u29 Z1502 29),Z6895,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),(R Z7560 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3488⟩,⟨⟨Z796,Z6048,Z796,Z796⟩,⟨Z1799,(R Z7188 u80 80),Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z7731 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3762⟩,⟨⟨Z1146,Z6284,Z1146,Z1146⟩,⟨(R u39 Z1987 39),Z7345,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R u56 Z2865 56) u64 64),(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4815 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1201,Z6362,Z1201,Z1201⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7386,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u124 Z2985 124)⟩,⟨⟨Z291,(R (R Z5058 u15 15) u79 79),Z291,Z291⟩,⟨Z1416,Z6548,Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z7491,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3245⟩,⟨⟨Z541,(R (R Z5297 u15 15) u79 79),Z541,Z541⟩,⟨(R u29 Z1554 29),(R Z6991 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z7643,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3582⟩,⟨⟨(R u84 Z968 84),Z6122,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u68 Z1848 68),Z7224,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2734,Z7773,Z2734,Z2734⟩,Z3857⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4842 u8 8) u72 72),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1292 93),Z6408,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R Z7415 u80 80),Z2171,Z2171⟩,(R u124 Z3031 124)⟩,⟨⟨Z406,Z5136,Z406,Z406⟩,⟨(R u124 Z1452 124),(R Z6600 u64 64),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z7513,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u44 Z575 44),Z5592,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1630 u64 64),(R Z7068 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2529 49),Z7673,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z6184,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1936,(R Z7271 u64 64),Z1936,Z1936⟩,⟨(R Z2786 u120 120),Z7804,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4871 u8 8) u72 72),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1351,Z6454,Z1351,Z1351⟩,⟨Z2209,(R Z7442 u80 80),Z2209,Z2209⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z485,(R (R Z5228 u15 15) u79 79),Z485,Z485⟩,⟨(R u93 Z1490 93),Z6680,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z7536,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3385⟩,⟨⟨Z682,Z5716,Z682,Z682⟩,⟨Z1749,Z7091,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z7699,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3725⟩,⟨⟨Z1114,Z6240,Z1114,Z1114⟩,⟨Z1966,Z7312,Z1966,Z1966⟩,(R u56 Z2843 56),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4926 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,(R Z6492 u64 64),Z1375,Z1375⟩,⟨(R u44 Z2246 44),(R Z7464 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z3182 u64 64)⟩,⟨⟨Z505,(R (R Z5258 u15 15) u79 79),Z505,Z505⟩,⟨(R u29 Z1506 29),(R Z6932 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z7587 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3495⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6062,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7194 u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7737,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3793⟩,⟨⟨Z1154,(R Z6296 u80 80),Z1154,Z1154⟩,⟨(R u39 Z2001 39),Z7350,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u113 Z2928 113),(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4820 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 Z1216 56),Z6370,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2115 109),(R Z7396 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2990⟩,⟨⟨(R Z295 u72 72),(R (R Z5064 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z6568 u64 64),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z7497,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3261⟩,⟨⟨Z548,(R (R Z5306 u15 15) u79 79),Z548,Z548⟩,⟨(R u29 Z1568 29),Z7022,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z7651 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨Z980,Z6134,Z980,Z980⟩,⟨Z1856,Z7242,Z1856,Z1856⟩,⟨Z2754,Z7783,Z2754,Z2754⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4849 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,Z6418,Z1307,Z1307⟩,⟨(R Z2183 u108 108),(R Z7426 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z441 65),Z5176,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6614,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2330 45),(R Z7521 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3320⟩,⟨⟨(R u44 Z584 44),Z5610,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1653 u80 80),(R Z7073 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),Z7680,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3645⟩,⟨⟨(R u93 Z1076 93),Z6194,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z7296 u80 80),Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7814 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4887 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,Z6462,Z1355,Z1355⟩,⟨Z2232,(R Z7447 u80 80),Z2232,Z2232⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z491,(R (R Z5235 u15 15) u79 79),Z491,Z491⟩,⟨(R u93 Z1494 93),Z6684,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z7541,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3427⟩,⟨⟨(R Z718 u80 80),Z5745,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1756,(R Z7106 u64 64),Z1756,Z1756⟩,⟨(R u49 Z2588 49),Z7703,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3732⟩,⟨⟨Z1128,Z6252,Z1128,Z1128⟩,⟨Z1971,Z7322,Z1971,Z1971⟩,(R u56 Z2850 56),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨Z244,(R (R Z4935 u15 15) u79 79),Z244,Z244⟩,⟨Z1396,Z6504,Z1396,Z1396⟩,⟨(R u44 Z2253 44),(R Z7474 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3205⟩,⟨⟨Z509,(R (R Z5263 u15 15) u79 79),Z509,Z509⟩,⟨(R u29 Z1510 29),(R Z6941 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,(R Z7596 u64 64),Z2435,Z2435⟩,Z3501⟩,⟨⟨(R u84 Z922 84),Z6078,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1818,(R Z7200 u80 80),Z1818,Z1818⟩,⟨(R u56 Z2640 56),Z7742,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3800⟩,⟨⟨Z1178,(R Z6328 u80 80),Z1178,Z1178⟩,⟨(R u39 Z2032 39),Z7356,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2946,(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4828 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1232 84),Z6382,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2133 u97 97),(R Z7400 u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3018⟩,⟨⟨Z300,(R (R Z5072 u15 15) u79 79),Z300,Z300⟩,⟨Z1442,Z6580,Z1442,Z1442⟩,⟨(R u109 Z2317 109),Z7503,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3294⟩,⟨⟨Z562,Z5443,Z562,Z562⟩,⟨(R u93 Z1590 93),(R Z7030 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7656,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z6148,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1865 u108 108),Z7249,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2777,Z7787,Z2777,Z2777⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4858 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1321,Z6432,Z1321,Z1321⟩,⟨Z2187,(R Z7432 u80 80),Z2187,Z2187⟩,(R u124 Z3080 124)⟩,⟨⟨Z459,(R (R Z5212 u15 15) u79 79),Z459,Z459⟩,⟨(R u29 Z1474 29),(R Z6628 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),Z7526,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨(R u68 Z605 68),Z5637,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1657 u80 80),Z7082,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2553 113),Z7688,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨(R u93 Z1088 93),Z6204,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1953,(R Z7303 u80 80),Z1953,Z1953⟩,⟨Z2831,Z7844,Z2831,Z2831⟩,(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4903 u8 8) u72 72),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1359,Z6473,Z1359,Z1359⟩,⟨(R Z2236 u108 108),(R (R Z7452 u64 64) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z497,(R (R Z5240 u15 15) u79 79),Z497,Z497⟩,⟨(R u93 Z1498 93),(R Z6700 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2381,(R Z7545 u64 64),Z2381,Z2381⟩,Z3452⟩,⟨⟨Z722,Z5938,Z722,Z722⟩,⟨(R Z1763 u97 97),Z7158,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2602 113),Z7718,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3739⟩,⟨⟨Z1142,Z6272,Z1142,Z1142⟩,⟨Z1975,Z7341,Z1975,Z1975⟩,(R u56 Z2859 56),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4968,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1407,Z6524,Z1407,Z1407⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z7481 u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3209⟩,⟨⟨Z522,(R (R Z5271 u15 15) u79 79),Z522,Z522⟩,⟨(R u93 Z1530 93),Z6951,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2475,Z7601,Z2475,Z2475⟩,Z3527⟩,⟨⟨(R Z934 u81 81),(R Z6098 u64 64),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1824,Z7204,Z1824,Z1824⟩,⟨(R u124 Z2668 124),Z7754,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3829⟩,⟨⟨Z1184,(R Z6343 u80 80),Z1184,Z1184⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7364,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R Z2970 u60 60),(R (R Z4802 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25110 ok25110)
