import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s27669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 7674674288259443916838) (lf 57349)) (node (lf 1286173) (lf 8265042144118633463824) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517))) (node (node (lf 40134926016521) (lf 1008913529116033048) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378440712) (lf 7822320290746845429784) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1679437) (lf 7527172400960118521908) (lf 1679437) (lf 1679437)) (node (lf 130307833036972) (lf 7305658325498614562824) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 87420906365063) (lf 954857684640227372) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638464533) (lf 819740902410338332) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804037) (lf 10402988040) (lf 14832804037) (lf 14832804037)) (node (lf 2056427) (lf 17181032462) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283269) (lf 6641512492847125954576) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 8265060166213724373022) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 16845832248) (lf 8389402717) (lf 8389402717)) (node (lf 3408169) (lf 17181212708) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597587) (lf 3449251) (lf 9003056044246666379320) (lf 1597587)) (node (lf 999903581552459926) (lf 7526974227183351070744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 109962706092076) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 1130534363923857512) (lf 7986864231) (lf 7986864231))) (node (node (lf 900799099506311300) (lf 954870333855924252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532865973856010252) (lf 6641539521041959993372) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 8265105214304626065460) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 1153030365385375752) (lf 7449976913) (lf 7449976913))) (node (node (lf 10035389073414974177288) (lf 1008913530995081268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025317) (lf 783713199668396062) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 1130537656016338952) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 114359142055956) (lf 3227907) (lf 3227907))) (node (node (lf 87421443301523) (lf 702640715028725776) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 963864884028997672) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 16509747227) (lf 794719) (lf 794719)) (node (lf 3178809) (lf 108864805060676) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 8707908146763358076998) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 900803493189976088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1008900882853265452) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 78074452492296) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932933) (lf 13087522846) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 963856087935942684) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 112163608428616) (lf 6510223433) (lf 6510223433)) (node (lf 8389566517) (lf 90169349013516) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 13690830883) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 7895981169550786134046) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239449) (lf 10403037198) (lf 15101239449) (lf 15101239449)) (node (lf 3244301) (lf 1153049057888632852) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 954842291477217296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548469) (lf 98964368425000) (lf 1548469) (lf 1548469)) (node (lf 17248821471) (lf 140754334023716) (lf 17248821471) (lf 17248821471)) (node (lf 3342663) (lf 17181573200) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 107212048400400) (lf 9076897090125446414440) (lf 2617434119)) (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 900815591307804718) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 101164197019656) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 8321826851) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433745) (lf 95667980976156) (lf 1433745) (lf 1433745)) (node (lf 14430150867) (lf 963882478765523020) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7674674273965792755724) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 15033983072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 810734802667208734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1130531059751780372) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 8560172038198548529174) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462613) (lf 8264925050528321617936) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 112158508154920) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 936849887965347896) (lf 1990887) (lf 1990887)) (node (lf 3539285) (lf 7305658340891777351716) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 8560226090190170095654) (lf 1138821)) (node (lf 846763051944411276) (lf 918813497142902800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605864921497911300) (lf 107212853018652) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 8265060162915189489688) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 900818889842688052) (lf 59928820162573) (lf 59928820162573)) (node (lf 909419) (lf 7674674271766769500168) (lf 909419) (lf 909419))) (node (node (lf 6420178585566483398790) (lf 107213927448620) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 112160655638556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416725) (lf 747682759421771784) (lf 16443416725) (lf 16443416725)) (node (lf 1711436585126035516) (lf 7305739393590442262542) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 7822230218758660702340) (lf 7822104113566684741648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 13288128539) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 129753513033766) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8560181070686570725444) (lf 1409359877)) (node (lf 319523) (lf 711652306692849688) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 112161729380396) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 140754334580840) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 107212853706780) (lf 1006739467) (lf 1006739467)) (node (lf 12684992677) (lf 86871887822876) (lf 12684992677) (lf 12684992677)) (node (lf 8117504253868195217548) (lf 7896107283534492270646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370640) (lf 9003056017858387312648) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 79724190736521) (lf 100063880175670) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 918821190502776862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650887) (lf 1130484879725854732) (lf 16577650887) (lf 16577650887)) (node (lf 3350935) (lf 134150351650836) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 6641539514444890226704) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 900815587817930792) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 2097403) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 135253084520516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 711647910458277904) (lf 9076897071433748742214) (lf 11074183301)) (node (lf 810742502000967812) (lf 963853888912687128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 7896017207143898185774) (lf 44535120437257) (lf 44535120437257)) (node (lf 860201) (lf 8559955857719852957704) (lf 860201) (lf 860201))) (node (node (lf 86321394720907) (lf 86869740642334) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 6641602571436743295004) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396644407632368042000) (lf 117661166649416) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 134705544077493) (lf 129751768203276) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7748434236364146507923) (lf 954875284275494988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 7379481342685233922078) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008923978503880856) (lf 936833944174329870) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3408145) (lf 114359276273686) (lf 3408145) (lf 3408145))) (node (node (lf 7896026205551489900678) (lf 6641602564839673528336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058205) (lf 954863182198259752) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 1130512369261789222) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490121) (lf 135255500439656) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10134560903) (lf 878296495538143256) (lf 1153055660864077932) (lf 10134560903)) (node (lf 1035927981061849222) (lf 7895990173451506008088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 8265060175009817395246) (lf 14027399365) (lf 14027399365)) (node (lf 8389501035) (lf 127552476479496) (lf 8389501035) (lf 8389501035))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 783712105391308828) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 14228095060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 8707800028486463782924) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626131) (lf 963886874261880899) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 7896026205547059920926) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 1130538756333289492) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 9076843001849941131286) (lf 3440927) (lf 3440927))) (node (node (lf 12416393367) (lf 7527082309176361648144) (lf 12416393367) (lf 12416393367)) (node (lf 1548473) (lf 1015848) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 1130533261190987832) (lf 1925315) (lf 1925315)) (node (lf 3473751) (lf 8560118002699601379364) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1153051258119880742) (lf 1138823)) (node (lf 8117414155484147122316) (lf 9664692240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377247941) (lf 810742499248603180) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1130531063778312272) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432583) (lf 878301993364799516) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 123155503644696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 8265060178308352278580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909359) (lf 1153022668803866632) (lf 909359) (lf 909359))) (node (node (lf 783713206245908614) (lf 11678277678) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593222676) (lf 116558702215196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 210014640521278) (lf 8560226076996030562318) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 17044108140563) (lf 702640709391581200) (lf 17044108140563) (lf 17044108140563)) (node (lf 516123) (lf 963857189998084126) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 16846028880) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 108863999754296) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 8707800059272789360708) (lf 2483134469)) (node (lf 1368227) (lf 7379409281792660979736) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 918828890305691692) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 1108016358136594459) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 774708756708950046) (lf 11476787339) (lf 11476787339)) (node (lf 15906349229) (lf 711654511353249820) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898083468) (lf 116560447045686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13651122103080490516530) (lf 1153051256106614792) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 9731940489) (lf 13423108168) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 1008893184392364062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1130504670935449612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 7822131135164449013776) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056347) (lf 1008901980485435432) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130504672546062372) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 134153707094086) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 900799095143686160) (lf 1153049061915164752) (lf 1105927)) (node (lf 8412526040113556504708) (lf 6715389545532692463640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101424440460528091144) (lf 7822239238048180518958) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638249700) (lf 6124994647185017716744) (lf 15638249700) (lf 15638249700))) (node (node (lf 86321394720901) (lf 95668450738216) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 94568469331996) (lf 16040452267) (lf 16040452267)) (node (lf 114912656949392) (lf 963880279742267464) (lf 114912656949392) (lf 114912656949392)) (node (lf 1103514964915290292) (lf 6125057699778824273932) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509587) (lf 112161125793868) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418967) (lf 7895990176750040891422) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159531028632) (lf 1130533258372415502) (lf 123159531028632) (lf 123159531028632)) (node (lf 3277077) (lf 135249997512726) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301653) (lf 7822194185559232315408) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 918844280247222312) (lf 516151) (lf 516151)) (node (lf 827427) (lf 1130533259983028262) (lf 827427) (lf 827427)) (node (lf 3457357) (lf 17181802604) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 7527082313574408159256) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 123156980039726) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 135249057988616) (lf 8389500973) (lf 8389500973))) (node (node (lf 25840603750411) (lf 900814488306475052) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 7822230220953321111580) (lf 12148170899) (lf 12148170899)) (node (lf 12544200348022960848916) (lf 963886876812034132) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986815033) (lf 8559964868217642598414) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516339658901) (lf 1008923977362178134) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638497305) (lf 109961766567966) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 1130517865746268182) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 91270471270436) (lf 3178789) (lf 3178789))) (node (node (lf 12416393353) (lf 810727106085814288) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 117656066375720) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440987) (lf 7305793448880598712356) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 7674728341350577111096) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 5829873772398985314328) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7822338331541218279556) (lf 7896026213243641315372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 918841536836894748) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068316684945203691532) (lf 1008889887736987672) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 123157382692916) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935598) (lf 1153029265873731592) (lf 16040935598) (lf 16040935598))) (node (node (lf 44531361898509) (lf 878301994975412276) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 954848891231698972) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 1130531058946473992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 8707538824106122330132) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 6715317483540607893520) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 900814488306286632) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 16846258284) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 130854232637496) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 1153049061109858372) (lf 4630814725)) (node (lf 29140078370853) (lf 711652312329994264) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 11543740460) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 140754334679156) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 900806791725080606) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 900805692213231644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 8265096208204882935862) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 6051198665889813790732) (lf 16577880243) (lf 16577880243))) (node (node (lf 936828446616682632) (lf 954873085252239432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255881) (lf 1130531059214909452) (lf 15101255881) (lf 15101255881)) (node (lf 3293449) (lf 7674737328758622568468) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488007) (lf 810727101253877776) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 918833285130780712) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1071946881670430756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162439) (lf 129756331606096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 1153056758496673872) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 7895981166252251250712) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512069) (lf 7527172397661583638574) (lf 13490512069) (lf 13490512069)) (node (lf 15638233288) (lf 9002686722688942260232) (lf 15638233288) (lf 15638233288))) (node (node (lf 112710479126669) (lf 112155286634531) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452239) (lf 774704906136551452) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 123158993305676) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 8707601870102859120652) (lf 974935) (lf 974935))) (node (node (lf 46731190542357) (lf 14228676692) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 7527082316872943042590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 1130493676355878932) (lf 778323) (lf 778323)) (node (lf 3375389) (lf 9076545764274534137878) (lf 3375389) (lf 3375389))) (node (node (lf 1261038683667218452) (lf 7379481334988652527632) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564855) (lf 109959484866600) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 140748629696550) (lf 1990885) (lf 1990885)) (node (lf 3375445) (lf 17181868148) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 100065759117336) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 963865986091106350) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307900154029) (lf 8560027915313891016712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448974183116652550) (lf 11543085091) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 7379517370382741323804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916741) (lf 698136016694919176) (lf 14295916741) (lf 14295916741)) (node (lf 206716105818168) (lf 114358739402766) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 117110136316053) (lf 5829855753602429288464) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511025036863824265240) (lf 900806795214782494) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956932425629850) (lf 16845668388) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 114360215797796) (lf 3162407) (lf 3162407))) (node (node (lf 1286299) (lf 819734305340571664) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 7527055302971760164908) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (node (lf 3440993) (lf 1153051257985663012) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 8560118003799113007142) (lf 90117)) (node (lf 10478164980977407000588) (lf 900799098633388048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 783720901484331052) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130517868967493702) (lf 6778560549) (lf 6778560549))) (node (node (lf 40134926082057) (lf 83571205759000) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940896786378424328) (lf 900803496679899160) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 59928551710733) (lf 109963242962996) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 8560036922513145774088) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938927759) (lf 1008900880973979692) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 7527172387765978988572) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482325) (lf 16845438984) (lf 16443482325) (lf 16443482325)) (node (lf 1711436585663037532) (lf 6789140487533087719438) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 6641530511650192507012) (lf 6715299469142098378768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717040857240) (lf 918821193724297246) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321693) (lf 13153894427) (lf 6510321693) (lf 6510321693)) (node (lf 3457321) (lf 101166210285606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 1153049060304551992) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 85772107743256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027664485213765386246) (lf 7822320301741961707564) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 1099005862830047336) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 963856087936163868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234469) (lf 6715326497336932417564) (lf 11611234469) (lf 11611234469)) (node (lf 121509793800333) (lf 1008905280899776564) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449944145) (lf 9076734907762302648328) (lf 7449944145) (lf 7449944145))) (node (node (lf 1225023080250851340) (lf 954863182198366262) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103915996881045) (lf 810734797835272222) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 1130538755527983112) (lf 14967038151) (lf 14967038151)) (node (lf 3260675) (lf 127553281785876) (lf 3260675) (lf 3260675))) (node (node (lf 100615582834835) (lf 711647908646338576) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 1008900880973791272) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 16510050422) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 114362363281476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 9003056051943247773766) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 918817891967893528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 7379508373079091216430) (lf 44535120453641) (lf 44535120453641)) (node (lf 860263) (lf 81372987424776) (lf 860263) (lf 860263))) (node (node (lf 42334217805837) (lf 954849988058832926) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142112669538808283150) (lf 1008892084880736284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 7822338331533634011208) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 108861046964236) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 8264916051025648255006) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295834777) (lf 16845488142) (lf 14295834777) (lf 14295834777)) (node (lf 3162383) (lf 1153055654958497812) (lf 3162383) (lf 3162383))) (node (node (lf 7895918115861830975622) (lf 1008885487810969616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548461) (lf 900819985864507432) (lf 1548461) (lf 1548461)) (node (lf 141302345490641) (lf 828753601303609382) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408201) (lf 129757942218856) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764917767) (lf 702645109250031640) (lf 1153055660595642472) (lf 4764917767)) (node (lf 819750800901554310) (lf 7527055291976643887128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012103) (lf 112161863598126) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 107761266884616) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046280383705464964) (lf 10939760680) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417361) (lf 7822203199355556839452) (lf 1417361) (lf 1417361)) (node (lf 16309199059) (lf 1008918475039309900) (lf 16309199059) (lf 16309199059)) (node (lf 135805928259798) (lf 8707691942095406694412) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86321931657363) (lf 1335420) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 7527091324072197799966) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1130533258775068692) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 9076689879462610255894) (lf 3522845) (lf 3522845))) (node (node (lf 10268893333) (lf 783705508321542160) (lf 10268893333) (lf 10268893333)) (node (lf 12819226783) (lf 14227767336) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1130517868027969592) (lf 1892547) (lf 1892547)) (node (lf 3359063) (lf 8560036937906308562980) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1153035864956862502) (lf 1204357)) (node (lf 990878240020267148) (lf 116557896908816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 7822230229749414133804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 774708756574732316) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 918817895189413912) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 112162266251316) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 8560117987306438590472) (lf 7449960495) (lf 7449960495))) (node (node (lf 711647915559436422) (lf 878300895061114926) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 7822338307344378200092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088509751603462204) (lf 7674674275065304383502) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7822230220957683957892) (lf 8264825971336519286800) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499739) (lf 10604216350) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 13288824902) (lf 8389369933) (lf 8389369933)) (node (lf 3506477) (lf 135251071254566) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 8707755023276515573828) (lf 2483101701)) (node (lf 352291) (lf 6346391613663047041048) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 7822338316140471222316) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 89620801191966) (lf 9597722763) (lf 9597722763)) (node (lf 11611185293) (lf 7822131141761518780444) (lf 11611185293) (lf 11611185293)) (node (lf 8707800064226900869260) (lf 112162400469046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522337872) (lf 9076842994153359736840) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 9731956877) (lf 107214598537270) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 10603528222) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430036119) (lf 16845471756) (lf 14430036119) (lf 14430036119)) (node (lf 3416479) (lf 135249863294996) (lf 3416479) (lf 3416479))) (node (node (lf 118208171548823) (lf 6715326490739862650896) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 918829986595848232) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 747687708499165220) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 17181474884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 107212047712272) (lf 8707908152260916215888) (lf 13221666949)) (node (lf 1026919682631049378) (lf 83571205537816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259970569) (lf 8264952088618760306734) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 8707529810309797806088) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 94560953106467) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 6715389547731715719196) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709085556937) (lf 123158724870216) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706416615636) (lf 134149814779916) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1220629) (lf 1008918477656555596) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 7527055295275178770462) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159665344664) (lf 1130517865209397262) (lf 123159665344664) (lf 123159665344664)) (node (lf 3440913) (lf 127553416003606) (lf 3440913) (lf 3440913))) (node (node (lf 7896026205551422750854) (lf 7379472327789397770256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 963870381587218472) (lf 12684992669) (lf 12684992669)) (node (lf 17248821457) (lf 1130517866820010022) (lf 17248821457) (lf 17248821457)) (node (lf 3375437) (lf 17181769832) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 783709901133471768) (lf 9076897093423981297774) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 8264925054926368129048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 918829989817319470) (lf 15638012101) (lf 15638012101)) (node (lf 59930564993069) (lf 129751499767816) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 17043571204107) (lf 810742495423397932) (lf 17043571204107) (lf 17043571204107)) (node (lf 3691405331) (lf 7379508363183486566428) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 123159664394326) (lf 1744981) (lf 1744981)) (node (lf 135805122822326) (lf 9076842996352382992396) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117108525670547) (lf 1008922871206674499) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772715033) (lf 8264961087021922041886) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827027) (lf 16845553686) (lf 1827027) (lf 1827027)) (node (lf 3473695) (lf 1153049058022850582) (lf 3473695) (lf 3473695))) (node (node (lf 101715094446217) (lf 98965710602256) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105533) (lf 963886874261880872) (lf 2105533) (lf 2105533)) (node (lf 1925283) (lf 1071957876786708536) (lf 1925283) (lf 1925283)) (node (lf 3490135) (lf 8707691955289546227748) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 9076870032243798425638) (lf 1204359)) (node (lf 1302559) (lf 8265096187314162008080) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 7527091331768779194412) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1130533262801600592) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 900805692213190684) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 10201563160) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 918833288352202804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040935654) (lf 7305793433487435923464) (lf 16040935654) (lf 16040935654))) (node (node (lf 783713206178758790) (lf 13087653934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 117658213859356) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 936833943771676680) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014103650366) (lf 1153051256509267982) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 30238247673875) (lf 6346382602065745772560) (lf 30238247673875) (lf 30238247673875)) (node (lf 417835) (lf 1008893186271871006) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 15570526312) (lf 15101305037) (lf 15101305037)) (node (lf 3375413) (lf 114361557975096) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 9076734940747651481668) (lf 4630618117)) (node (lf 1400995) (lf 7526983234382605828120) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 116559775957036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 783715955963707422) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 774704900767809564) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 117659958689846) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1153052355618258952) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 13422362691) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 86869740421150) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 936833944040112140) (lf 15101255893) (lf 15101255893)) (node (lf 3547567) (lf 7674674278363839266836) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 8264852992934283558928) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 95665833492520) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1044925283906158628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260741) (lf 135253218738246) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 918841536031588368) (lf 9003074071839315427408) (lf 1006706695)) (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 12101532526851584983048) (lf 7896026214343152943150) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 128108541542600) (lf 7305586267904576503816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95117487743109) (lf 107214061027368) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 7822194192156302082076) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 1008916276016054344) (lf 123159329734800) (lf 123159329734800)) (node (lf 134705476960436) (lf 7231862344203410636812) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 46732801122323) (lf 112158508154947) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322663) (lf 8264925058224903012382) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 140747891392526) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 17181098006) (lf 3162391) (lf 3162391))) (node (node (lf 31337759301641) (lf 8264916043329066860560) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228243487) (lf 13422362664) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490125) (lf 135255903092846) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355835527) (lf 918817891968114712) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 98966247473176) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399305) (lf 11677958190) (lf 14027399305) (lf 14027399305)) (node (lf 7315497005) (lf 17180983304) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603750407) (lf 900827139401121836) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 7896017197248293535772) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879316) (lf 1008922873085821012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852597305) (lf 9076473702282449567758) (lf 7852597305) (lf 7852597305))) (node (node (lf 117108525703317) (lf 117656066375747) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 7822320294045380313118) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 1130531059885998102) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 101166076067876) (lf 3195173) (lf 3195173))) (node (node (lf 828746454143238280) (lf 100065222246416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 123153624596520) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8560181053094384680996) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 8560226100085774745656) (lf 1335435)) (node (lf 105014031999119) (lf 6346382606463792283672) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 8264961094718503436332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 140754334384208) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865973856059428) (lf 711654505716105244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871693) (lf 12080611380) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040902830) (lf 7674737322161552801800) (lf 16040902830) (lf 16040902830))) (node (node (lf 44531361898505) (lf 918833285130903604) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 963856090486456348) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 1130533257969762312) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 90169885884436) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 7379400270195359711248) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 918828887084204072) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 16846274670) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 134152767569976) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 8707800060372300988486) (lf 9463472261)) (node (lf 55528357437477) (lf 783709901133512728) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 954857687324721196) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 140754334695542) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 918821190502998046) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 918820090991149084) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 954863184882860086) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 6789077436038792790028) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 963880277192015907) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255833) (lf 1130533258238197772) (lf 15101255833) (lf 15101255833)) (node (lf 3326217) (lf 8560181044298291658772) (lf 3326217) (lf 3326217))) (node (node (lf 118208171532423) (lf 900799095143464976) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094009373) (lf 12080021544) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818512) (lf 1130534359360454692) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211591) (lf 130855843250256) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 954842291477438480) (lf 8781713156148537688168) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 8264916047727113371672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 109962840309806) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 9076473698983914684424) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 112163272884264) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 6715398554930970476572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 13691224140) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 8781388846397831544844) (lf 974903) (lf 974903))) (node (node (lf 46732801155093) (lf 14362001475) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1130504671472320532) (lf 778315) (lf 778315)) (node (lf 3391773) (lf 7674674279463350894614) (lf 3391773) (lf 3391773))) (node (node (lf 1261038683667218440) (lf 7527055287578597376016) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564847) (lf 13690830888) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 140754334040102) (lf 1876163) (lf 1876163)) (node (lf 3391829) (lf 17181884534) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 954846689523949592) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 7896026202248525037592) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 1008901982364893230) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 8707601867903835865096) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9961448981879765196806) (lf 11544059948) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1482805) (lf 7527091322972686172188) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 1130481580922486792) (lf 16443416787) (lf 16443416787)) (node (lf 206716105719864) (lf 127552879132686) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 99516339626117) (lf 684626310882066448) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 112160789856286) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 11141341222) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 127554355527716) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 7527172381168909221904) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 95669054717996) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637)) (node (lf 3473761) (lf 1153052357497307172) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 8707691956389057855526) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 112159850332176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926090784102505085681668) (lf 7379508371979579588652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 1044943975603830854) (lf 15906709733) (lf 15906709733))) (node (node (lf 79790579942186610048679940) (lf 711654507528044572) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154485291) (lf 112160387203096) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 7822320306140008218676) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 8707610875103090622472) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 96217938911371) (lf 94568939749420) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 109961632350236) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416773) (lf 738675560167014408) (lf 16443416773) (lf 16443416773)) (node (lf 1711436585663037500) (lf 6789149494732342476814) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7822122132367603810436) (lf 7526956208386795044880) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516157) (lf 116558836432926) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 13154607172) (lf 6241820749) (lf 6241820749)) (node (lf 3375405) (lf 114360350015526) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3539321) (lf 9003074058645175894072) (lf 1089541)) (node (lf 8191210140077751713934) (lf 8264843990133075312664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736542807803314182) (lf 7896107278036934131756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1130537662458789992) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803498022609030) (lf 89620667662364) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234445) (lf 7379409283991684235292) (lf 11611234445) (lf 11611234445)) (node (lf 130305886822541) (lf 7527172402059630149686) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 1153035862943596552) (lf 7315726417) (lf 7315726417))) (node (node (lf 1225023080250851336) (lf 963877534855512118) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702322458773) (lf 819741997224230942) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577716439) (lf 140747891343368) (lf 16577716439) (lf 16577716439)) (node (lf 3293443) (lf 129752305074196) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879251) (lf 6346391609265000529936) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 94566321848360) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 16846340214) (lf 778327) (lf 778327)) (node (lf 3391803) (lf 127556503011396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 9076843028238220197958) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 10200875032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 7527082325669036064814) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274537) (lf 7305577260705321746440) (lf 7047274537) (lf 7047274537))) (node (node (lf 81000833945388945089052676) (lf 963857187447791646) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567594852390) (lf 85770228793372) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436416017) (lf 918844283468480584) (lf 5436416017) (lf 5436416017)) (node (lf 68727329300565) (lf 114358605185036) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 774706005648179230) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101141145) (lf 828747553117241358) (lf 15101141145) (lf 15101141145)) (node (lf 3244303) (lf 90170020102166) (lf 3244303) (lf 3244303))) (node (node (lf 7896026205551489900690) (lf 79173159026704) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548445) (lf 918834384642424872) (lf 1548445) (lf 1548445)) (node (lf 15101305041) (lf 1130504672680280102) (lf 15101305041) (lf 15101305041)) (node (lf 3424585) (lf 130857453863016) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 878287699444989976) (lf 1153056760107286632) (lf 4765048839)) (node (lf 1035927981531652258) (lf 95667712540696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512009) (lf 7822338317239982850094) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 108860778528776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980976582794) (lf 13087244328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11678351504) (lf 7895990175650529263644) (lf 11678351504) (lf 11678351504)) (node (lf 14295916691) (lf 117661971955796) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259766) (lf 9076626823570268815372) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99516071190675) (lf 1015875) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 100066161770526) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810635) (lf 1130534358286712852) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 8560226081394077073430) (lf 3359007) (lf 3359007))) (node (node (lf 101715094462601) (lf 6715425569931664982032) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564857) (lf 14362001448) (lf 1564857) (lf 1564857)) (node (lf 1892515) (lf 1044936279022436408) (lf 1892515) (lf 1892515)) (node (lf 3408215) (lf 8707610890496253411364) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1153049059096592422) (lf 1335429)) (node (lf 990895282651873428) (lf 117657408552976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111747322053) (lf 7896017206044386557996) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 140754334302278) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869320014209030) (lf 878296495806578716) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11745452171) (lf 116558433779736) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 7822338320538517733428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 8707691939896383438856) (lf 909415) (lf 909415))) (node (node (lf 783705509597364358) (lf 819750793317302307) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 7896125283639350624284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 828747552714588168) (lf 134704470204565) (lf 134704470204565)) (node (lf 210014640652382) (lf 8560117990604973473806) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7822230220957885309060) (lf 684626316519211024) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 8265096195010743402526) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 16845946950) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 17181229094) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 1153030369411907652) (lf 4630585349)) (node (lf 417827) (lf 6420178589958019465240) (lf 417827) (lf 417827)) (node (lf 127007083520135) (lf 7896125292435443646508) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 86865915215902) (lf 11476770955) (lf 11476770955)) (node (lf 15906218149) (lf 7895918118056491204636) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132620) (lf 7896125297933001785398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317388120144) (lf 1153049057083326472) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 9731956873) (lf 918844280247222339) (lf 9731956873) (lf 9731956873)) (node (lf 9002839869819446395028) (lf 954849988058611742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 1130494775330652172) (lf 16577650839) (lf 16577650839)) (node (lf 3449251) (lf 17181081620) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834823) (lf 7379409277394614468624) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 11677319208) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1130494776941264932) (lf 15101321375) (lf 15101321375)) (node (lf 3178821) (lf 114362497499206) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 774698303698001936) (lf 9003056057440805912656) (lf 13221798021)) (node (lf 1026915284114751620) (lf 6420241640352802766872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 7527091332868290822190) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 9002677715489687502856) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787531) (lf 94568939094056) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452199) (lf 7379472334386467536924) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 13422788680) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706416615604) (lf 135249326424076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 15944596496403) (lf 1008918473160097859) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669463) (lf 95668115193886) (lf 135802102669463) (lf 135802102669463)) (node (lf 117661972889752) (lf 1044920335231418382) (lf 117661972889752) (lf 117661972889752)) (node (lf 3457297) (lf 130851950936086) (lf 3457297) (lf 3457297))) (node (node (lf 1253401) (lf 7527046280379342618640) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 1008906378532012072) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 1044926383417786406) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391821) (lf 134156257230956) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 878301993096364056) (lf 1153056760509939822) (lf 13355786375)) (node (lf 31338833174565) (lf 783709906368053272) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 116559910174766) (lf 13490495625) (lf 13490495625)) (node (lf 7315693613) (lf 130851011411976) (lf 7315693613) (lf 7315693613))) (node (node (lf 17043571204103) (lf 819749701120606252) (lf 17043571204103) (lf 17043571204103)) (node (lf 7717969971) (lf 7527082315773431414812) (lf 7717969971) (lf 7717969971)) (node (lf 64327135043605) (lf 14362312790) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913385) (lf 8559955861018387841038) (lf 7986913385) (lf 7986913385))) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655849) (lf 819742001921966110) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1130511268676403222) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 9076870023447705403414) (lf 3490079) (lf 3490079))) (node (node (lf 10268876937) (lf 7822230214356251344912) (lf 10268876937) (lf 10268876937)) (node (lf 2105529) (lf 116556554731560) (lf 2105529) (lf 2105529)) (node (lf 1990851) (lf 1130534360702631992) (lf 1990851) (lf 1990851)) (node (lf 3359067) (lf 9002839860469435924516) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1153052357631524902) (lf 1335431)) (node (lf 10551960982613777399830) (lf 954842294161932304) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840311429) (lf 100067101294636) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547813) (lf 1130534362313244752) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 900805692213452828) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 8265105198911463276568) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 116560312827956) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 8560172030501967134728) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 95665833664558) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 123155772080156) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672326) (lf 1130517864806744072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720439936224313406) (lf 9003083042754686468110) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 30238650343447) (lf 6420169578360718196752) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455200006170) (lf 783720896249823272) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101304989) (lf 16846225512) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 127555697705016) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 8707908145663846449220) (lf 2483200005)) (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 117659287601196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 140754334629998) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 878297595452440606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 783712100156768284) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 123157516910646) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 1153055654153191432) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940557) (lf 13423370312) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 6420241643651337650206) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150857) (lf 1130517865075179532) (lf 14430150857) (lf 14430150857)) (node (lf 3178761) (lf 8707691946493453205524) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532435) (lf 711647914283483152) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 819754091852234792) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130531060825522212) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293509) (lf 17181491270) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 10939924496) (lf 1153051260938453072) (lf 1543577607)) (node (lf 30239724216359) (lf 94568200896536) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532530700077006856) (lf 8264961095818015064110) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542600) (lf 7674521149379438624776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112709673787525) (lf 100066497314856) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745419407) (lf 7895981168451274506268) (lf 11745419407) (lf 11745419407)) (node (lf 123159329702032) (lf 116561923440716) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 112163273277516) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968320663) (lf 783713204902936606) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 9932333076) (lf 761939) (lf 761939)) (node (lf 3211543) (lf 9076536757075279380502) (lf 3211543) (lf 3211543))) (node (node (lf 31337759285257) (lf 774698309066784784) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 954873077803057192) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3178833) (lf 17181818990) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 918841536568459288) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 810731504132325400) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 8265096203806836424750) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 6125057697579801018376) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81604190059559036492267526) (lf 918828892922937388) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 8264952078723155656732) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 1008923972597448790) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716105818216) (lf 90169483231246) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 99516071190661) (lf 123153624596547) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 7896107270340352737310) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 11006148635) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 107763145932836) (lf 3309861) (lf 3309861))) (node (node (lf 237595) (lf 7822239221555506102288) (lf 237595) (lf 237595)) (node (lf 614467) (lf 6715398563727063498796) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349)) (node (lf 3375457) (lf 8707908128071660404772) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3408249) (lf 8707908139066776682552) (lf 1597579)) (node (lf 855771350710796430) (lf 6420169582758764707864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 819749698503360556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1130533264412213352) (lf 7047274567) (lf 7047274567))) (node (node (lf 684626317392527492) (lf 13087506460) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532857727317475340) (lf 6346391615862070296604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 7896161325630509187124) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407344877742) (lf 8560181037701221892104) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 963869282075697204) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447573) (lf 1008892086760243228) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 1071941932593037320) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 85771570872336) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 11543085096) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 16375832692) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 135252279214136) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 9076734941847163109446) (lf 10000343173)) (node (lf 29140078338053) (lf 810731499300388888) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259987013) (lf 8265105209906579554348) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 76974940848136) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 10940039198) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810471) (lf 10469310492) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 8265105215404137693238) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566565) (lf 8559964867118130970636) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 963880277192015939) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 94568603549726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430052505) (lf 1130537656284774412) (lf 14430052505) (lf 14430052505)) (node (lf 3178765) (lf 8560226080294565445652) (lf 3178765) (lf 3178765))) (node (node (lf 118209782210711) (lf 918813493921382416) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 954862082686615592) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802128) (lf 1130537657895387172) (lf 193520556802128) (lf 193520556802128)) (node (lf 3227975) (lf 134154378182736) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 9076870068527682142312) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 774702707113295896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 7822320302841473335342) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 90169080578056) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 1335336) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433773) (lf 7379481341585722294300) (lf 1433773) (lf 1433773)) (node (lf 5704933395) (lf 7896161338824648720460) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 9002749775282748817420) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465157) (lf 14362894422) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 7822230222052832739358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 1130517865612050452) (lf 778267) (lf 778267)) (node (lf 3440925) (lf 8707691947592964833302) (lf 3440925) (lf 3440925))) (node (node (lf 1261038683667202056) (lf 95667175669776) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564831) (lf 954875276826345512) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 1130511270958104632) (lf 1876131) (lf 1876131)) (node (lf 3424597) (lf 6789149506826970382372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 963853888912908312) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 819738703387082776) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 7527091336166825705524) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233580) (lf 1153011673687425032) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87420906365067) (lf 11543273516) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 100066027552796) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 206715971502136) (lf 130851414065166) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 117108525670533) (lf 6346364587667236257808) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107974297) (lf 7822338308443889827870) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 16845684774) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 134151425392676) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 109960827043856) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 7822203208151649861676) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130534361507938372) (lf 7315693605) (lf 7315693605)) (node (lf 3490145) (lf 1153055656032239652) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1153022670817132582) (lf 1106053)) (node (lf 10478164998020038606860) (lf 7822338300747308433424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 7527082324569524437036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760533807327459983364) (lf 878288799225069596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 7896125281440327368728) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 7896107282434980642868) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1153012773199069192) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 94566322036780) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 7822320292945868685340) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295802005) (lf 1130493675550572552) (lf 14295802005) (lf 14295802005)) (node (lf 1711436585662906428) (lf 7231952417295469838350) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7822230220957885309074) (lf 83572547584016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 8389369941) (lf 16845930564) (lf 8389369941) (lf 8389369941)) (node (lf 3391789) (lf 127554489745446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1153056756886061112) (lf 872488965)) (node (lf 303139) (lf 702645113075236888) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 900814491796176940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803498022609028) (lf 85770229014556) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 95119232770189) (lf 7526983236581629083676) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 109963377180726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522370664) (lf 8707908112678497615880) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1225023080250834952) (lf 100066497888310) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 6936804533563976614036) (lf 900806791724859422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038103) (lf 698136016963354636) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 130851816718356) (lf 3326211) (lf 3326211))) (node (node (lf 87421443301511) (lf 6420178585559972954128) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056383) (lf 819750793317302312) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 2097307) (lf 6376054815) (lf 6376054815)) (node (lf 3522875) (lf 134153572876356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 702640711203520528) (lf 1153049061244076102) (lf 13221601413)) (node (lf 99517413499013) (lf 954846689523728408) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 98967723868206) (lf 57729796874309) (lf 57729796874309)) (node (lf 860233) (lf 7674512142180183867400) (lf 860233) (lf 860233))) (node (node (lf 81000834017446539126980612) (lf 1008893184392585246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328842320922066958) (lf 6420241642551826022428) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510223377) (lf 116561655005256) (lf 6510223377) (lf 6510223377)) (node (lf 68727329169461) (lf 127552744914956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 954875276826345539) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 6641611579735509680158) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159665344712) (lf 1130511268139532302) (lf 123159665344712) (lf 123159665344712)) (node (lf 3375377) (lf 91269531746326) (lf 3375377) (lf 3375377))) (node (node (lf 7896026202252887867526) (lf 6420241635954756255760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 12214255656) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 1130511269750145062) (lf 17248821469) (lf 17248821469)) (node (lf 3457353) (lf 134155988795496) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 711652308504789016) (lf 1153052362329145452) (lf 9597689991)) (node (lf 1035923583015338118) (lf 7822203197156533583896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 7896125293534955274286) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 114358336749576) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582788) (lf 783720896249823267) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 135805928128694) (lf 8560181039900245147660) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 117108257235091) (lf 1597564) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 7822239229252087496734) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 1130537656821645332) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 9076734915458884042774) (lf 3408159) (lf 3408159))) (node (node (lf 10268893321) (lf 7379508356586416799760) (lf 10268893321) (lf 10268893321)) (node (lf 2105535) (lf 15033172008) (lf 2105535) (lf 2105535)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891)) (node (lf 3424599) (lf 1153012775078117412) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 8781713119864653971494) (lf 1597573)) (node (lf 990895282651873420) (lf 123154966773776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907840344261) (lf 8264952087519248678956) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 1044949473161969744) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209028) (lf 878297595318222876) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772016811) (lf 117657945423896) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 7896125296833490157620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 9076626821371245559816) (lf 7449927727) (lf 7449927727))) (node (node (lf 783713206245908618) (lf 819750800632234030) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025196665124454420) (lf 918820094212669468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014640652350) (lf 9076626824669780443150) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1237015) (lf 5829873768000938803216) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 954849990743326750) (lf 516139) (lf 516139)) (node (lf 8389369885) (lf 13959913552) (lf 8389369885) (lf 8389369885)) (node (lf 3408175) (lf 107764488110136) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 8560226106682844512324) (lf 1409392645)) (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 8265060173910305767468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 140754334613612) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 107212987236382) (lf 13624254603) (lf 13624254603)) (node (lf 12684992653) (lf 8264852999531353325596) (lf 12684992653) (lf 12684992653)) (node (lf 8707854107422429315212) (lf 918834387863830582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 8781713103371979554824) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940559) (lf 13422362659) (lf 14026940559) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 963857187447570462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 828747552983023628) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 7231862348601457147924) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879239) (lf 86871082516496) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 963865983540641832) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 828752501791981604) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 127556637229126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 819734300642795536) (lf 9076843033735778336848) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 6641602569237720039448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101532530700077023300) (lf 100067235512366) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108541542600) (lf 82472499068936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093899) (lf 107213926793256) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452175) (lf 7527046286976412385308) (lf 11745452175) (lf 11745452175)) (node (lf 123159329734856) (lf 954873080487510088) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706416484532) (lf 17181016076) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 29139004465171) (lf 1008918479804039244) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418983) (lf 7822203200455068467230) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159665246360) (lf 1130531059349127182) (lf 123159665246360) (lf 123159665246360)) (node (lf 3522833) (lf 134150485868566) (lf 3522833) (lf 3522833))) (node (node (lf 13745439023113) (lf 94567664025616) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 100063880069160) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1130531060959739942) (lf 843877) (lf 843877)) (node (lf 3440973) (lf 135255768875116) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10134610055) (lf 900803493190197272) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 7379508360984463310872) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 117659421818926) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 134149546344456) (lf 8389501005) (lf 8389501005))) (node (node (lf 25840603766799) (lf 878301994438541356) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879364) (lf 15033401440) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913337) (lf 6789077437138304417806) (lf 7986913337) (lf 7986913337))) (node (node (lf 86321931657349) (lf 116556554731587) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655833) (lf 7527172388865490616350) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 1130512368188047382) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 9076897045045469675542) (lf 3522847) (lf 3522847))) (node (node (lf 12416393365) (lf 8264952072126085890064) (lf 12416393365) (lf 12416393365)) (node (lf 140750240579768) (lf 1008923970718318632) (lf 140750240579768) (lf 140750240579768)) (node (lf 1990819) (lf 1130537659237564472) (lf 1990819) (lf 1990819)) (node (lf 3391835) (lf 1153022670682914852) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1153056755678101542) (lf 1597575)) (node (lf 10551960982613777399822) (lf 1008885489690476560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 7822239236948668891180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 900827138327379996) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 963853891463200792) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 117659824472116) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407344877742) (lf 9076680864566774104072) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 107214061666350) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 10469998620) (lf 134702591025331) (lf 134702591025331)) (node (lf 12617996332616565440534) (lf 1044920334828765192) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105568) (lf 7674521155976508391444) (lf 2105568) (lf 2105568))) (node (node (lf 47830836387863) (lf 6641530507245635469328) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 810742494416699432) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 15838961772) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 129754720993336) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 9076843027138708570180) (lf 4630683653)) (node (lf 1351717) (lf 7895918115857467949080) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 1130538762775740532) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 810734798842003486) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 810733698323644444) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 12214829110) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 78074720927756) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940553) (lf 954873077803057219) (lf 14026940553) (lf 14026940553)) (node (lf 65424767508519) (lf 6641602572536254922782) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150809) (lf 1044920335097200652) (lf 14430150809) (lf 14430150809)) (node (lf 3211529) (lf 9002839851673342902292) (lf 3211529) (lf 3211529))) (node (node (lf 118209782145171) (lf 783705503087001616) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 900818886352863272) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818524) (lf 1130533259848810532) (lf 193520556818524) (lf 193520556818524)) (node (lf 3342661) (lf 127557308317776) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 1153055658985029712) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 7822194189957278826520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614661) (lf 819750798014988334) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638249672) (lf 8707538817509052563464) (lf 15638249672) (lf 15638249672))) (node (node (lf 95118293082253) (lf 107214597963816) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8264916049926136627228) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229187940496) (lf 117661435084876) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974963) (lf 8560027917512914272268) (lf 974963) (lf 974963))) (node (node (lf 29139004497941) (lf 14227767363) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 7379508364282998194206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 16845537300) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 7305658333195195957270) (lf 3424537) (lf 3424537))) (node (node (lf 10330428896601853558792) (lf 6715398548333900709904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516127) (lf 1008916274136809512) (lf 516127) (lf 516127)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349)) (node (lf 3244369) (lf 135256305746036) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 7527091320773662916632) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012041) (lf 954858786836348974) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 6789140484234552836104) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961376916589078724614) (lf 918841537910636588) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308953267) (lf 810733703155580956) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509764628) (lf 698134917183275016) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693418338862825528) (lf 108861181181966) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 117108257235077) (lf 5756068777307456864272) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825541145) (lf 8265042151815214858270) (lf 3825541145) (lf 3825541145)) (node (lf 1663131) (lf 11007123492) (lf 1663131) (lf 1663131)) (node (lf 3326245) (lf 108862657576996) (lf 3326245) (lf 3326245))) (node (node (lf 253979) (lf 8264961079325340647440) (lf 253979) (lf 253979)) (node (lf 680003) (lf 7379481350381815316524) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181)) (node (lf 3408225) (lf 1153049058962374692) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 8781695115361749106744) (lf 1335443)) (node (lf 999886538786652302) (lf 6715317487938654404632) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1071984265065775208) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379382255801213173892) (lf 954848888547205148) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856059404) (lf 6420178592157042720796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323589) (lf 954862085371232308) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 9076689871766028861448) (lf 7449976937) (lf 7449976937))) (node (node (lf 1224988445433233416) (lf 1008905279020490804) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973625493) (lf 774706000279437342) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 1130534357481406472) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546404981246148614) (lf 7822122127965194256400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 954857684640038952) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 16846323828) (lf 6510338135) (lf 6510338135)) (node (lf 3522871) (lf 17181376568) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1153035867104346182) (lf 11074084997)) (node (lf 55528894341157) (lf 819738698689347608) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 963864886579478572) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 8707493781512778776584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957888517) (lf 10603749406) (lf 24740957888517) (lf 24740957888517)) (node (lf 34637770711055) (lf 954848888546983964) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448785) (lf 963870384137617462) (lf 5436448785) (lf 5436448785)) (node (lf 8389566549) (lf 8707538819708075819020) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 109959484866627) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101239497) (lf 1130538755796418572) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 9003056024455457079316) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145159) (lf 9664004112) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107741) (lf 1008905279020367912) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 140748495478820) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 135253889826896) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 79173159247888) (lf 1153052362060709992) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 6641611576436974796824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 7896107279136445759534) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 91268592222216) (lf 15906726091) (lf 15906726091))) (node (node (lf 6346382602072256233604) (lf 117653516083240) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468561) (lf 7527055294175667142684) (lf 11745468561) (lf 11745468561)) (node (lf 7718232147) (lf 954875279510765644) (lf 7718232147) (lf 7718232147)) (node (lf 7986896951) (lf 7305739392490930634764) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801187861) (lf 15033172035) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 8264952079822667284510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 1044920335634071572) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3473693) (lf 9076626829067826954262) (lf 3473693) (lf 3473693))) (node (node (lf 84122774184073) (lf 7822203192758487072784) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 963882476215304232) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351)) (node (lf 3473749) (lf 7231871364596804927524) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 963877532842246168) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 109961363914776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 100067638165556) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 6789149491433807593480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96216999387275) (lf 13087637548) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286629) (lf 8264961085922410414108) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470319253) (lf 1130485978969063432) (lf 134704470319253) (lf 134704470319253)) (node (lf 2056435) (lf 135249460641806) (lf 2056435) (lf 2056435))) (node (node (lf 117110136348821) (lf 6420151563962208682000) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 7896125284738862252062) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 12349300792) (lf 6510321741) (lf 6510321741)) (node (lf 3326247) (lf 135250937036836) (lf 3326247) (lf 3326247))) (node (node (lf 1269899) (lf 7822320286348798918672) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 7895990184446622285868) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 1153056755543883812) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p27669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46f433d428f851e0eca3d7d15f0f5d475e35986e2a3a3012c8e851d58c6219428e9c2290c520972890c63122414746235841ca39f1efc8e3825aa39b07c405251cb8a0e0612157c2af054a0eca8e4d0ed0f75471e3f9877ca38b15b425347b98f5a209c3dc8424894b0acc25280e2a3871cec3d487c1084947062f3869c8a4f149c2908578a37f19f48dec5e70d951dbe03c876ea377184c282914ea1170fe484551b98c4e144c21351b781161ce63f98738a36b079c03480a286bf18e4036843486bb0d741d0835e8f43089c3d0474590321d128d9c52b086946c60058007038146be00381c2885f0fec217433180e610ca196c33107320cb2875c07921d546b6294842ea357182432741c98076027400880e2838b072400981c4a35346a48d58f7b04f23e528d5c27d04fe3dca8d4ce691cc209ec72e51a79fb23e041838f2ca34b390c73783071cb9468e117804504911b4e09f81828d9f1b4c2ec86ce8d0b006406790948d031a142eb8680a34311cc2e6519f8996164c258519d90661e264098788a3370a1416451998c2e094227ec4fd0af1465e32e8694a32b02ac06f51938d661b328c8c3df06ad463e09f81c2a31b17548c5c5d70d29461626384bf19b11e1e8c287868483089c01882970481462609f81888dd702ac07146e78dce1784375482d872a20b44155185905e20f2855c1fb215615e20b5c16b2309461e25f818c908b21143d3c3950f561e9a19fc33f107e1e76410879ca30b1664837420f83f2083a8c1c3db0d2946060ff81f901c145fe055810aa2fb08cc1448022a2bb01648ae517b8c561a4a8bcc0150be145de08e8fbca2eb18a4212517385ae18dc34b442587e610928b8c6350d2545be1f98065084d45b616c8110a2d70bbc1d9513183ce44c28b4c04b0309459e11886370be1459634d8734828f051c29084e8a2c7458c4f886bf13d9458e36086c31429458604487738ee6457e41487368fab451c3ea515d87e6109404487b9104e1cd241cc83910761f628adc0130032042a688c44d088234428acc4c7137d455e6f783011acd455635f8d66a2a713bc8a8c8310fbb20843ee514f87f211b4020841c8d6f17c437f86b70af145363158650905b20ec3d14245844e436c122472b905a1cac8a5c7f70b6d207e41886f90e5b1cb440f51498b021c0a203c3f1080d451e41387b8a28b0cdc5e15143844e09028a0c069013d44fe1dc8704a27b18ac32746b58dfe1ad289cc60d227219f289dc3f10bee111c203513985ba044235ac6b50af11e8618085f9006a090a3bcc779104e1e82073c13f03090396072800901cd423e1f0908ea26f165c20684a8a26b07dc1e78195042944ce36c870ca0fb0ef433b8708844307ec110418d8b1619bc83e41878a3243843b440a7830e002c0c640a5814e001c052513180d20292897c04b08311c7e39b871d800a1c7c38e512d815e125c071512b8b7244a63899127a0e61fd2892c7f90eaf20843ab51238c12105a890c231069209a288fc5f904814476118863104cd446e3038650a2330bbc1ac51178096062288ac13f038d10c61fd8430a227127c269511189c215e2887c617009a106a3dac7f30f6944364148772886314ac22e8430a217117c31790fea21305041d9477780920c940c447298e521dda883c023016b07fc05a510585a60b341d9510387f610c287fc3fb08651dbe1fd91028e671dbc2dc873310011d9687f8764a20718f421947618b2a1d82880c3cb041943fe41d87f4a1fb05f40b58022a1f7059c0bb8022a1f3179c366420d8b32083221bc3fb086d43de87285b8a1eb0fec31e8436a1bf07e486f426b846218f413550f38b26132c254474190321d0286ec5f70bf61ab2405c1f921b91ece0b087b30ea3202c3a850f18d661b2a877c59309511e663998798a1db20a43d750eb8c7a09a23f1c83b0fc543a63ad87f6a1cf20bc3c350e5a0f21fda871c7e3107620aa3f5c7ff0fd5438639687e6a1bf166c86ec3c5041d436e3da87f30ee941c62cd9070a1b31b041dc8706a1af19245e950d5a1961aa232cc62d0c9d195e32b85d50cb1434e2f085e70d2543462ea85d70d25433e3988834a19b20b4338872b101e1ab2865c83910762032864c2dd1671204684f867110661aa4397c72f1021427e1dd909ea18f0f441b49092a18b1c44861d0731055430641e90bfa0f242b61db90aca17b0d8485dc3a905b542e606d820ea16f08cc11a83b2a16b11f42bc50b38c921aaa858c2711efd42be037810aa15b163c36087068eb720bc3ad50ab828e08823cac82f0f2942a61fe83ff0af1429e26d84f2a14b136c28c50a3a0f61ab2850c671053d427e2c786710e114276177909b850e0f1c1d9509983ea163c1025097879205c48375095841e082c1e48188a1270ba419f50918b1e1c1a847c1fb03520882846c6070c9d422e309841c8d37209c3bc46998d223bf2088c6990bbe1a6a087c10f00220442401c6910db61c3a38dc71b1006174a844c7130592421e420879190261e42842c691210716a43895081859220343c6c83b0f1941fe09f8022844707ec111507d8d521c2483dc80f20f320bc416507790761d9283ac8430edb1ffc3b65073907620e2838c1f901ba1d861e5820e8e631cc43b047498eb620bc3a4420d83f205cc106506f83f208322dec47b094d16ee2de85530b75) (q (ReplayFast.packedGroup 6 0x79c034822900ba11947f991fd1da93fc62328ff09e6302a407b4f2f85760b9209dd0ed00ba08a410981c3038a463c09d833304be03c438e8f2f1da600dc75c4f2fa3e200bc7974ed7970e0654659472780d2202476b80a901ee084c0e1918f02763cc40178726a47b0e6c10743438686071a90bc06123c947f61f880a923e200cc3d687430e3203dc09d91fc9fe311b47f851398b26129a78dc333038d066e89c819b242e3c6c7a251f1806647c2907c6b3241d48ee2ff84089e3729fc6648199032e329c78d8b708e43066421340f98e4203e289cc6572271473e51a8f1b14f1173e2b685cc833748cc2e7819b242e195c01d91cf0262479e03580a0a39f07c47bb8f451ee63dec7b8833504ea471a8d5c3c520dd441e1ee821c9e370f8410e4c7f85e205222e7cf790b9e48ea32ac62d0ca924c6637819d189d24be31691d68b9f07b490b81f123760cb489c91e71e8a3c6c7b98f711efa0cd41828c7f06ba18b48d5419b9dea3b047bc9217239e07b491d922d24663dd47a280a90066121c1f8805b199224bc49889fd126a025c048910716e2066c7bb87190e4e1eb43e085cea47748cc7bb843b1ee91c863a28720a47315c425447b9806647c430e87b8a46f01ac3a851cfa39e07b40f891bb065a320c91b8f72a20f087c2b59106a46f3c6c1828f7ca46b1434845523380da440a883c21d043e0e841d1856d0292441a8e7d13903e246ec8d5862d1ee63dfc3778f7ca2733de48e7806d2271473e8e78f78a46311f405a50bd87be42f2917c487080d173e2e78406a42f01a48da800b03ce070c0e383e1242e088a916cef502323b02911c61d0849471e8ba91c723314886302864ea3e3121c89d51cfa20644e241dc83b22e946e6307841aa2733dec2208f76a267032401150d3a1a6483a88fc13f231e071c85cc3e1214316b411150958b2a082a41dc7c10efe096a3a8c2d70c6e099a002c751000920be31e84349053160c2db482783f24252285c6330a15208631191ce9033197489c4817877a4282409c3f92459202601d9222900f019c91047ff8c0a19423fec3f323711fce03291f08fe3089c88f47ef8b4a44ca102c1f50409085e0fb82168f57166c85c4243844e090a103c1f5040d080e0fa8202880b0fc4202440b87e2102a10cc1f7043108560fb821484bf08a412f42578452095a213c3f3084d096e114825a84b308a412c479f8f561e7a3b1c7ab0ec51d3e3d5874e8fa71ffc3fe47c98ffe1f4a3d4c7ff0f911c9e3d487268e771ea439d47258fe61c923dfc7f30f7d1f4640987d08f8f204c3e3478390261e0a3a6c8130e991f1641087c48f2f20843cb4723905e1c8a1cac82f07291f3641787cc8f4b20ec3d2479b90761e6a3ebc8190fad1cfe414873e8e33209c38c46b1902e1ac22e9c8090ba51fb640385d28abf1fc42af47a58fda157a391c7ef0abd0e563d28394800b1c8c00247218e42001238cc71900091c9639280048e4f1c9c00251bf8c1a46fa8f4c5e70cf947760fc91e8a3a7017c8ee519980ca474a198c3fb066117f61179198848317f4120414787fe051a8bac06522e91e8613d87a0a25f0fe4897443180ee10c2891c3f922451d860fc8760829307f40a4429184660a42133c23104cd0996118826488ff0ff423f420983f20822105c1f9041508460fc821084a308bc128424f845e093a125c22f04950936117824c84c708c4131441987f2106220fc3f9083d19963808664886b0fec21a42f9846a0be2274c3ff09d109261178248843f07ec10f422583f6089210ec1fb043942461df909088370fe420d441787f2105a8ffc63923fd448603a9120a3c301c48f0426b80f209aa887c3f9221d48b6250841aa4570ea41d18358a4531b6c4cc52278046178c13352258342008a911c13101394886096809ca43f04b48e6521d8032037a90dc06d243318d487f435f88ca0fec294835ea42f16b42a7509d87be427290ac2fb0311476603591d88eff1ea43bf51e584ea4792909c47d09590d061a083b2a423019c0969208a41f18cc371520d808211b48da520b81660432895c5a12255482604e8009021909a6118826904ce0d0488246858b361a128ecc23123b146b631c91aca40f13bc8e0c7f70fb720bc3ed50f580f243d2285d1c10dc513f628584fc88130fc4204425d845209728f2c2290c3e47928e7c22923ba0b048e751c38c3a470a3f3c55f0fce20843f851d98c764762902c6b3240718ec37151f983d647e2900c77f0ba61ea440451b380ee46ca8ffc3fb00ee14bc21a51fd8426070a3a1c8270e8503d605480f4a3f707b48fcc03d014546f6304850723791e8e41d87a3072947de2ef8650a3d747ac8ee51f58846021a8f9c6050119173e2e7842488471cec3d487c107e6108a8f8c33523a547be0f6803d013d10ce1fd862f08ce10ca875c23121d547b601e809c883b0fe420e51eb81f21d143de51e98b32082a32ac6550bb21b8a8f3c631235711bc8d54753904e1d4a8f2c33504b90c5e18b91e3859e0eca18ac31d062a0eca8d9c62f07f6118c8d951e185aa44728efc2bb0219471e8e387be8947128c24c8578a3bb188c2124353869e0d4c1d94805905220142e951db8c5a1942047c23104d1023632e867e80030234000808ea3b30d2c134511587e200b420441e183c244528e8c62b0d2d46f61fc91d0a2bf) (ReplayFast.packedGroup 6 0xeec05c8206a6b3185412851dd82e64772995c3c9265541f62bf90f720f943162d390c4a6af1b6485253558fca41e495153538b2a425a9a8c83f0e214c5636083bd0ce21c1441888330f2e1e2498a534f81b2082a9a6c6c10d86333a3c9c79b0f254d2e2c090d8a693139c0a4534787b60b929a2c23906e619241f68fe8a68719245ec534187820e041f7533f80e2098a99ec2850ce64cee061829ea0bf192482f5339850a095416253378d821be299ad1ff105e0d6297fd2ff1061420e1eb9082a6671a44988533186e64c52997d3010df941a638b9068a10b0f4c842532d876a08e41b98310a65705c4104532989764352993c61104994c962c7867126221c22966c14b259949ae306926b0cfd4c8e2c58708a6431b6c17488450e214c7e37c92990e214c4e05b9312a63b01d4131531b8c22092a161c25505854c6686192a4a62f12442ad85b2a62b08e414d839306154c4e0a58208a6230a1441588330f1a1e2439782c5053609c4353530f8d8244fa986c57d0b654c2e06c90dea6130b845a45307850a0a7a982c6770b161c2a981c58b20f90e361c6830ca6031e6441252ff8fba13ca97ec26123214b662d292d8a5f720dc95152f98fd6146295cd0d50d52156c95c880ea5ef1fd483992f58b424a3a979c6db0df14bc609680b49073136c36c84f310721c42977c5a720e643161eb92d881a7169c1eb86d9218a4a8a065c0d301954bb634887128197032c01152eb85de0caa974c60f08394b9e3cc87e0a5cb16a494752e38b0e1be49448706a5ab0ba41dc92d4a5c31e743b452df8b2a41ba37bc6db0e224a6437b52d787964b5a96ec4e502914b6e3b187e0a5b31b6438852d78b2a4a0296ac30d0f2e4b4e4188706a5a3192435652cfa1461c0a966c6bb06554b2e12a833ca5931b6436d8ca8a58f05e419552c58c921bda961c69121a94b063378702a57f1afc3608c84a57b161c86c52bba0f21afc38150d5a1aa1c4a95cc7cd09214ade2d6908ea56b19c484f92b3a33a0a6a94ac6e105d24a52958c3d507ae2d22946c3e325194abe1eb8711255b41d410b52ab82ae0812954c83d254f41e486c52a58b0e1afc38352a38d7e4242950c17f20dd4a7e36d906ca53b430c383529b8df24a66396883ea52f1f742775295908a1c5227dc4fb0af14a4e2ca91aaa5231b84388528f87a21b6c388528d82064282945c63104c94a2639688308fd71fac42152878c2a092a942c8310e5a1bf2941c8330fa21242940c0d7041d49fe28486cea4fb0124124527b831e1b541ad52798c16092a93bc595101549d612582490baa001c1334f578b2a083a740c0772205394e1ec837f07dd39463a6876a80c33d5c030806500c63942030cf571d0201847294f5780aa015c02c8f56a4e7077c8c75271807e0932000c1d5240a1dcc000507f80de41fa3c7c62904b51dde2848776896317e401587370e6a443434d87f1048612c41da82850c3e015c258825d05d20f341ca878f059104ee25f813aa4df01cc90c523b89da48ea936c2fb048549ae2f386d0a4d30114126526787ce0eca09dc13b080d495e30b9256a4a301249284ed98c063b62932c5af04453f8630b804d1fc1498e0248615064a093a930c7e50a29497e0238418883f185c026841ea4bb00b4045525b828613a292cc52b08b220ba92bc04d0839495624a849d0a3f148c28f8578a4a7141c8975235809648d2409c04710254946305924f863e093a925c30324954936301840688bf18bc22f524b8c02090a917c603245d49263118027023a4572332c47b0cc9491e177835aa48b189412d4bc3866a2f0a8b2c62500ae046c160808922ca096a921c4710cad117e22f8330a48304bc086523f85520c6c124522d8c7a099a90ac2a307650ad618d82b4a28301ac051473d8e321cf4063477983ce45021bcc77906f1481601b8301048547f6030833504b9479617783df06b5477e2ea90fea3b306940a441e580d20794051511f807e01ac7f84ff38c160932394c7b70e52090a15ac2b504913fc6318860b1fc3023c133824f213a09327efc617049d3df630b824c9eef0aac1264f7580d2079404e4f45807e0922798d10d06d2090a78dc06b01393b7624084d09db705c41e4859b20dd3b6601c8409048613ac90a44b18c3e09dc12d44ab895615942584ed58d363b548cc80191e353b5631480650d36477c12d400380063bd2769c5b70e461fda760c13f222d189e1778326833718ec13340f78292008a001c00303363de407b8ed308ee017c21c91d91efe189c21287bb21da01ac7bd846d03e23dd48f888091d813b4e001819b08ee3dcc7bd86f10de63dfc9028f7c9da31f542124eb9a392474a3dec50d083d1ee62ef867a8cc319843a2c0ad05211c9e868914c82771eb48a3917480073bd40cd8477000603dc7b88f7b033610e48ba87c10efe017c7a291e51ee60fb47c040fb890a44ea07bc19b08ca3dda001c19b08723de403481e7101248b476a805f1da6000c7f187b91da1000e0cd840100be3de41f98069101248b421c82290c5245d43dd87bd0f8243b43a2877f0e4e04ec2fb91fd01ee03ec00182c12276102476d848509d63b642a5911f1d7213b440c8edc9da73b4c2368fde9da7017c1f98069101210e4114862922ea1eec3de87c10e8a1dfc393846d1da604ec7984ed59daa11947f04ed59fe2))) (q (q (ReplayFast.packedGroup 6 0x11ec23e8290a72b15a42bb939509594fc683793f1041d4fd60228ff2a7e701148ca53f18086038a9f7c20f20de010c37553ed85e60eca9f5c0ef042d4fa62ec85d50dd14ef69de832ea7cf043c7808c7101de2e229f2c221044601bc08653e3813a11e290ac3c7062648529f0c019038d4f7e2698fc0a7bb19bc7e853db80d6098a9ecc39305894f5e0588290a7ab3eac6a28f80a7a70c4c1d953d186260ae29d5c599275519961458664a79f169c10b53cd87c20eca7bbc0451eed49661e49258a79706742d38214a14719bc25f90a326454f262b884a6a78f0f1c0bf80dd04214c8e3379322a78b19247e553c38b1e4d6a9e0d09f0b1e433c9ad53bf8ce23f429dec3a905714eee1e4906ea77302f49bc52c387aa4b0a09dc4c502754ad61df92b48def0f4437b53b78afa13ca8f5c05f23d51a160048684a5db0f5497653a78b3e42926d7c6011b5d4e6e02c939aa62b0dcc98a52af8b524aba955c3b7255548be018922e868705141a144a5808e12929c0c3bb27014c162d493a6a5230f4494850db877e436a926c03924991e3e032878ea47700dc91d527380d249ca950c3bd26094a061e59280a4b3166495042b5808a0ad28d6c07724b11ff61fd91ac80c7018c3fe53b587ba42823d5c1f90f554ece1e2820c8f7b184c3de4f7d809a3df2417c079105d17f602685fca7630f749b753af8afe12ec2dc53818b1a4e029d6c583076e16dc874937ea75741bc10780ab21f94e9e1eb8710a59b0efc2c7875b20f208149669090a747161c0ac83bf04094a462d29290a71f16249ad4de58b1a37929c4c5a10b6d481606b932a9053167c4144187830e08528fbc2171ca204928e5c3c904190016054802f000946de2d38197042945e62db91270e21457e0d483e106ad436e2c782069db3166c1074de58176081a6f0d0ed221a3b623dec04b0f79376601c8603081134960fe81ff1a493736306915e9b7f172c38b4daf860e090a24fc60f093d36ae1608339189d35fe03781ca9af7121c5ed4d458c063512394c60300721ca241dc0651075351601c8d44904301944104729a4760c1c3944d778072180c9268409090213ac8af4d5f8072180c8a14d4d802e45e26a2c40721b6450a69bcd3703aa46dc3ba483b8c5220ea000c603000134de30192049a5f34bc4c08159132d34be0af815b12ed1d4e3b88753033d34961178045004534762fb840688af115c9c44d13a1ee1c22684c045274d3416026850c99f3044c6cb4139827237349d541399a1a4eb468b41139af615dc2b48d7f1a4a3414308850d055a011402684a9239633dc089813899ef36bc68b8d0904ea343209ccd7f1a0a14340268045004a001c02482ad1a4a35ec3a88d771a2604e46f0827f1c1d04e609c8d4d04fe351209cccf70aee15a425481f900a604e46f28d371bee357c054848707e211240ea89411612021c0a88736827333dc2bb8569095207e413f8d2f027233e2689cd131a3a1a8c68b4d778c224752682cd251af634146bb8d0d275a4ea468b4d779af634946828d7727524eaa6bbcd7b1a4a34149d48dcc9a0b36ac6828d0904da3432692cd7f1af636fc6928d769b7f15dc2b4850d055a011402684a90d01349630286510c620fb46928dbf04de37628e5d1f72745465e02591ca9b6736cc9d88d169aef35dc6804dc38c6e0b5c8cb4d7f9af634049c792431afe09fc6c94dafa75e4eca6d5cdaf04f209cc6d54daf9b8609bc6d74d779aee09f46c953ab9bca09f46d74dcd84fe4eaa6d9d3b51b9a09bc6d953b584ee09f46d553b39bca09dc6e153b19a1209c468253af84fe09cc6e653ad84f609fc68253ab9a2e09e46d952218c6248820efc1df01394e9e30882b7049935ee9d593a7275235ea9d3d38f1afe09b49d353aba71e35fc6c9827b274d4ea631887fea74f4e946bb4931858224c45a653a5807e14329d1c6050cfd4e3e1f68da6a64f07f40ff938e8a1b0ab499343258a1a0c929d0c60b0ca54e7e3b987a0a73b272406189e8a73710fc212539982664e5e01d80a0a2c345848a153958aee07e42b481ff01ca037c02384a6a727144c4ae411385aa044a9c8c26f011148b62a2853b085d35262d48216822707fc0fd8071022534ce2c783bf0e11349e03c922c99f326744e780c3140933de67c8cf7022e04646894cf799ee046c6994cf999f2349c08e8d48a39707f40fc91caa49316a49729075226905862219248800b00140b0538f8bb617740115385a70a36128e8c65d23a1272e4fd899b0186272a0a8d0ed0e3a054420250f9a1f219f29acc04926b14e36307938c893f11a424f8505082d4e3624f808c884f0164213538b83fa07e40248184864b0c940c553898c1e4e221a5c34b0dc94e2624f841aa70f0b046314acd93962b3405d8c1ea433117490c53859b1610f46c944cf8b96133a9aec5a326b94e0e294835a9fc318f403c8fe0a703030c103537f8b064aaa0ddc1b50376008a9acc32526b14df61fc83fd094d4dee2d092f5224e16da9bcc07d024d4dde1f085af037a0882368c5e10baa1b429bac58326b54dce1f081a904394dc62d781ab043d4dbe2d781ab04414db61f081b904394dae2c1935b21d216da9b4c58326b64d9e87485b8a6cb1d942dd53638b76048c400c74f10014d860408126a6bf036c108535d842e0a863b285b6853b0a841c4829ca6b7) (ReplayFast.packedGroup 6 0x41dc8398c1b210603a434382daa9ef057c361830ca9eb18bc2f85099a0e64bb262ac3d507a23152272c3bf2131138e27284e305f14a561e686910b4a4a52a79c39305fa0a62a78c4d51f79457e1e886e1067e4a4287cc60d21f139fe9b981a91cfe457aa77c60b049d48ae166922a96bf42b45af42cb86e6303a163c2cb071e0b1aa76d0ad29d7430c96c54e98c0e19442f086cca9bb537485650998eb641e484c83052121296e2c78a5aa7870edc2c4815f0409296e95593c314b5539e01e8182a9cb37948679322a7970f3c9e554e38baa1b325a9cae716a6163c95492e4a9c3051417c54df8eb608127efc04d1fbd537641a87312555536600580130139521ea438f94a96b01140218326a8e31b6ca385499800e0612071c011000e038aa32c01d001e037aa28c5a907ae0852a1dc6490ded352601d91e698370f5c6a44a2599de5364a328c1b28a204541e083810e2e2894a668a91287639ca512cc37022a2f9c512807d1ce652cca4c94b4a99b0f8ca6645718b2e12bc2b8850ea9a3010425554cda8d6041c034821ca89f531401f83269837306c67754378872493260dc3c118360deca3283df289d306ea6c836328a2533492c943718362f34a688cb8a86f533492c945129b20d8ca1b8b4316622e34a68c3bd250b192494292a4a86f53641f694d907020454548819529a250daa6dc5e10ca15366a3294d787820f6ca2754d58d023f42a66d45129993a1e13a8e86a50b1afc94254d38aaa1462a68d43b1521533e14680cf246128969e08a24a99b30dc9e08b14853f19c414f48258c1a19f23cfc79f1049532e31d86e8a9931cbc35354c7877a19c440b92e1a33a1c1219dd2e106754ab684183d70b524ab2a62c327295a0932a61c6110cf91c563708714851f1c0414754c18c0a1944a5fc5df0cf952f60dc81b300454fb637f93eca223165c8884e5f9cd2397c1388e5ca977001c086549981722c52535d49914d552e6004809ca96f289403e8ac2a96b0fb47674e519ca22a62a59d4670076004406f535f8b360f249af54b18eb64d6a3b4c7eb0a2907663b4875703b14fe692c83c903f2166c76d87ab0d0a4fe49dd494b9296253c01154afa18650e2934d4ad24d20c9a741c3d51d0549ee2d483d720ee41cc93d54ad864e185419554ab87c20d6214fc3bd053e1c2e8ce870aa79b0bbc9e654a98b1619bc38554a786521844a0054a5877a4a920ebc7690eae075a728c07d17e5047e728811ea947210c3b691b6a927524c38441c180de0702a50c37700fa077215ec3cd20e61e6c15e87a2a93f0a1414c549d80ce0272844c3d52111526e242924c85930f5434882c8a93301f45d8549787ba088a97dc15925f552561bb81daa927154c38954918c721b92a32d451022a0b92a1ec6dd09b6067428c471f8e3e022a741d43d172539fea32835a963b310405c8b1c9ceb39fc73a827b1d05523ea37819b06b55166a2c8e611f0609dc7ca548d8dba522e26d81878b4e061a95cc4bf07aa1a4495c47498e92049aa44c58902b20812a43c2711f05518611b9460a90b06b497e4803879a200aa41c6911f8952062f185e90d2551fe1ee83eea8fb0e841f7541984aa5062a3bc0bb040550de73994371ea55146a2883db28ed37961df8de4a8f71b649575479877e4262a3bd45107ca51441ec83dd16d6515c1f3836d1f3d50961eb85a9284a420aa3acf8d066e3e7aa39c567277551c636c8cbc9d3710f474d545185ba5142a37c2ef06ad50861df858f284151b6110806f044551ae04e9467007a0822a34c56b0441519e01d809ca8a35144a33837b07da0994131933f0c6201d410e8fcb0c92515aa17d42f1d0d519ea33945107da369c1f68f8d1b5248547c0827104de3f2c739865708ea11bc2338fc11f563ed4301803902754f1e2cc93c6a8cf51441f6942b1761519631d807104cd518e5d89443166151860a58326a5f70efc84c876325f5517e32386aa96d72dac62a545d89d215e25b5d44316d5516ea2d827904e63dc2a2dce5f04da3972a2cd45904ea09cc73454599f0e09fc72f545797622f3459883cd2879515638b9340a8a71bcc7e2543f84aa50faa28c3c7289f1c5c1f7544d86320ecaa25c2f10765482610e8067241151268038e8704f23f9aa23c27b1ee1511636d8fdaa8870f4ca1e481580d2071a3a7c74f1029506607793eb0d2250643b5544180d6066aa1fc36d1f0550f634893eb20ea420aa1dc07d17cd50e62d292eca86f46c47ba54358b5244d2a19c58b09121c22a18c2e7064d50be73e82711d5950b60e382f1027e0c9a9f3c11527cd50ae34881111fa90af615e870ea853063c0f9542783d20882a12d075042949ee982927b0429508e11a93fea8431c2486790daa83f15ec84b541d8e020a2c1d953eb8b524faa912c1a72449506e3388285053550663c882caa7f703749fd5415a82a306a19ec1a125b90af61c982bd0679505e2c783bf282e0812a01c10728054b8e35f92e2a6bf05ec9af53cf81de0f4c9e75417a19e4242a0ad3c315fd504e11180ab27c9504603a8266a81f1b2c195540d82d205ec011540b83760882a04c47d27c9501e7ea8fcb0d3e3f42a02c3a907360ca2a01c105004542ae11090ab038d5006194832b00920932617c671185d4ffe1788022a7fb0ef42c793c3219e1c229fdc59b04214fe60b48022a7ef)) (q (ReplayFast.packedGroup 6 0x555e2d18d12a89316b41ee8220848b180c12247738ee6492a73ed44904e609b473e539180564e42aaac2ab1ef94fd615593f4a2df18a48b74f839ee63e0c1378e60a72f165c25750058b4616e489393049e070f147814fe5aa464e5a742cfe51cf63a341368e849fcb401413c82731fc940167f5826f20090916122840aa933004ca4c5519878254641f755538ce62e92101d367040529ae1ee8a6aaaa306541e782a0aa9f165410853d1878e0ea49e8554d8b1e16cc8729090a2bf0ba48af52c785de0df4963554b8e5e1feaaa4c62f085d551e89385baaa8b160c4ce4845850a211497655438b3e16da97fd2bd0d8e4bfaaa0c3b7040954fe038911c8a371b6428d553d87aa45e2a1ec5a7287951de2c694768d0b07e43424219879e08626a4c1311a9154ee1e2947e867b059c19e4daf806a36baa9cc60723a94dfe1db937e896309dc258415187e2054276ac06f1da935de3068d769073169441c532187a24c82998c3b52661344e2c08d12a66b01dc99a547383f20c7ca398e76a253168489485b6aa4b14aca925537865248d41935535a6f62c02a99c3bd0e0d54c62c08583115154be1dd8206aa5b0e5c1ad52278462489a8ecc16523b154ae45086bf11514fee07793faaa53433c981552780ea463aa92c0770869548e008800701bd1d963b285b8aa4326444e289c101a6268aa8fc63d0be1547622689baa77b4ef420c551987420e5c194551582860612207c47907f2103c2f8550181620eca9e6c1fb2799534ea06906ea3b3139c8ec54c98afe15f450354bba21e105c8978613065952e68788328a96f50042f086caa90f181c3058328a8bb517420c546fa1ca1c1a9dec04d277945e62d09178a8bb0f240bd804704110bce9f686ca85e30bc41d682f328b9518e0c782a0953b02ec54e40d581aa008a938c61124e1476617891d8a8af3edc7de86f31f2551162c085830afe2c3a281d4871ee513ee28184faa7a716042c1857d1631400e3ad93809fd31ef41944fe39ee60a5c7cb460f8c1e105a720c3a1072e0cba71ece411c7a3b1408b8e669c7b046408d8e3c9fbb01b475bc03f01411d963b282149c833be475b811d1c810a862d182a1042939e605e80b9154d39de18d93d29ceb39e47ee8e7704e209f473a4fdd9cf209fc13a8e749cef39dc13b8fdc9cf339e47f1826d04f239d27f1d00304de3a2a73ccfe91fc609cc73c53bd878e011c02593bca8331784274541580de01c4a3753ffa16e4ffc1d9540f8bc217543654ed981b23b62a05c5b90eca085a9fdc3d326b94fae2c0857f0afa337a9f3c56302914f8619586b327b352b4a0753478fa616ea99cc07f09861142992c59f0a294b2e00893e08317004c003818a8433169c0ce82188f0f4c1c3c392ec8f271e4c1865295a9a64362947d0830ce61daea648840867750d43b587910d2209549ec833aa50f1a4499c42c5850a0b12904c69107764c928c5cf7d2636468c255433b87ae065419d514da29a18ac8c541d9832e07648db51a7a5da430c991433b867650d287cd0c30e113dd6174951e9e1b468c93e8208869f0d3c8824f058c2a1b3269bc02d1a6d3c0e2cc820e98ab545462a85f09aff01bc0e14109821235fa0e0c10903813a0e03394b90215394600494ba9a9b0024003810a997b536440a4c69807e0272084c0190026042262acd4d003a0422620cf051e0609c47864b6b84aa0db49ec92ca96bf098c9ed807503e52d4e0fa81f7155d2bfe2cd816f1d052b9e94c86fa952b0a1494a4a6b8b5e502a2aec3cb27f50d2632b8fca8597192485142bd944a326416583c3144a0d2415e93b305ba394c5358a950d9e54642ae4a6ba8fe3e7c5b5836528ad0af616582dd06920b2c1e18a2514d60d8c1bf8c55152a15745b58ae716a6510c5af82bd10552a561bf83dd2762511465e86e72a0129ae5f383ef1ca63e7c1ee836516d50d2616582dd06920b2c535855d0772518c838864921462e04a218c6894d70b2c1e1811515fe50ac535434985960b749f38be705960f0c512811507ba0fbc1c19377069239cc72894b700fa29ac85694af15290d261c1920906923dd47c6803d007e469c7c0827118812bfe1ee8e7328d601a4904471587a21c52573cbe715ce2bfca0c8aaea17f0f549f54ad7a50e4c6c8d185fd24fa15c2165ca2519320b2c56b8c36988353a47e54b1d84723e0256bca2515ae08e494780b7017a437c98a8ce295af2fcc36086711fb243e47e84a5ba68e0fba165cb1d144a2f9c1658ad718821b0485f90ad103a20d496287310db6505452d837f1f3d2c765f38239144a3e04947931b277e2c72947cecf23463e020ebc1d704294806338951c9d07036c10542598452480412c455d9d0631ea15ec3b920e60af42ae928e8d6f18e435b54098ada5022a8fc285076a0e52a8ec6c10e09528e1eb94a325b130be6178ce30ce63102617c66f185d546e2a184d4aa331b047ec55178c2219eaa8ac01b002a0422a89c6dd0df1138e27183b2aa23104c02754e5877e539217bc2f706b1543e174830aaa1b13547e05445a88a542e9b786e68d2717942f58692aa13006400580e0aa0f006407047158b4a1c5215ec2e9057954161dc9322aa074f0c86792bcaa031b647ed54ff8d2231c201dc03b01c1457e0cc915ea9fb0bd41ad42bd8db60af2a6ec58f29b953ee83992d8a9f3) (ReplayFast.packedGroup 6 0x3926aec3370c7608940b08bc51c26498c70b8d4b89162f8435f8bdc9a2300ccac04bc58e02545a19bc161066e12142438d11178934c63058d299eee34ea688c04919ff182c7bb850d1a752f16243848524c62f1467e92631a1237a4ab48e1c99fb34c469e86f31a712f16931863b084200642e9831f0c2249f47168d3b1a2211e40f78cff01ae029a19bc1610c76089421080190ace2f445ee833724a20c7c0f7847924fa029c9408cfe866f18ec1128be10d7e058431d822524c61c0419b8e250d4a545c71643379bde236c38086ff074e0eb4117860b0be218c431683591bae38dc19b8bc482c318ec1128d5d1a5233f40b08bdd17c20c848aa4cfd8c76357469482250032159c2b9850f0c2a352c67e8d609a5312142438d631a1234a26a5cbd10a6a2f7c49786d91ad133f638086a50cf6358a0b0c63b044a35746a586ff0d9618ec6ae842100321c0437f839f075a08bc6b3832b1a22093c007803f008a17c467e84791a5205843158d649a970e7c2b383ad0ae6184430a94ad1ac6359c287848517ba2f843638bb89a8f451c30e939a805301640148d2383aa022a31dcdbf1b510d2e37f863b069534465ec8bd50d8e2eda67fc03f063e07ac498d4d9031118e638091728ba7012492744a788e607b468f43798e0219ea198cdbf1c1900662e98018844b15d42b384a91a12129a00ccd95066200646c684451a05032e6888d15088a380a00cc331087200fc00c822529de3f7c0658e071bea347c035806919fe35ba065c331044a3f7c01f94ef01960064034806b026e0de421e8d9486f310e41d383ad1bf2371c6b691cd0c723772112c3a70032019c2b78069044a01ac1988439075e0eb42b983791a4635cc065860b0cb244f41b0853105b6351c21d8d4b1b9635c44988e149a8f0ebc1d382db0ade08946e38d471ada24c46fe4d739a1e443a065cdf50195348e1bc83311a46182c30b8df51c0d348e19893a506f200fc21c85750ace093415584ad221e37d432b8e0686f310e41bc8d1f826e02921bcc33106f2347c2e98e069a3f006403483311ade01ac67fcdc9074e0eb431c81f11bbd18e61b18275066a0d5c5e343798032073417d806900d618e421e8d1f06c6348c1bc839f075a33fc6b64d23873e0eb46e38cff83da33fa1bcc33504ea0de490b4d1f873e0eb40f881ed1bba33fe8dd832a8c7336542e9c4390cad006601f83310872028c050801907f2176c2f1824f026e10e41cf83ad1bea174c84684319c0e032e6fc843b1c21006621c803f014210c400c80a3073e0eb411791fb03e218e40659269049118e601f84390aea0ebc05092f1086300fc21c83ad0ae608bc31c433188720ebc2ba83ad0ae608bc1fd8331086200fc7ee806d026204b405a8639804646d48fd814886630cc451f84390c7237e48878cff1a1f15d42b38d052aaa12b267fc639147e36fc71446398662113431c956b19fe1bc437695830642385c6df8e3899ff15bc1fd822f0ace1c042ba83b10c2e1adc70c8dbf1c7518e637f8cfb0c72380267dc6f10dda37741908dfe886308bc1988d0f0c2e15bc1fd85670e0215d41d886b71a4628fc68c843924ae14143768d2086630fec38083af0aea1bfc1d8856f074e159c1d6822f0862112c198951f0d6e17c431a8d7300ee01cc0368cff06c20b6c67d8d0b1a4636ac68f4d738862112c1178331087235cc37f870107f617c431a957d1a3d174e8fd81f106550cc6218844b0872185430885d50bee0fc419891df00a201dc03c806d19fe342c68d8d2119f6187c8b88d1f0cb60b0412f8f051a45097e11486af0672174c3bf825e886328fc21c84311a3201b48ef8a3f0862346421c806d1ae700fc7ee83fb075e15d41d68573045e09348da91fb0292008c06592f0947f08bc30594f48863112421c8e11147e3c1471384311ae64e0c8758dcf067245c4aca8073220610041d78575074e159c097957b09a21354257853b008a0aac8ca9473070556566a78dcf075e0e9c71082db0582313a9c1cf05074e0eb43b78360947f10e42188de70dfe0e9c1d68d7303a64e0c6e7835704e60cd451f8d3f1c4e1bbc36c8e251796185429b86caa70743ac9c1882ea4bb01540e9925cab27367c3798d80ab2300b407d551f8e021bfc1fd951eab1f14b4a48c6ff24053c1637f86389a7f1bfca4846398c7214a437142b78e023f3c69f82b729851c762fb844b22291a76380869c8327064c38e43218dfe0c84782558d8a5a1b8aa7ac7010dfe0feca7a558b808a0aac375c12b0dd537ce3808575076215bc2b38e011be656261fd86b6864b1bfc365404d809a0c92ac3c69f1f9d561603b852b08b2440aac1c6ed1bde1414a074027804e047404455818916101aabfc5050d9555ee380957aa2e31c048b8557d8e021a7c68d957b855a530a92ec44b24b955e62839256aacf1b6462949258db224926f8d5671be21bcc71b55678de2559aabbce192aeb1bc46f155738de23772ab8c52b1d0137d66fa8441088e37ca6face03087a37d2ab7c6150d951a7631a869caadb1754371556b8e021bfc11783f90c2e17c2ab4c6f31c59559e3768dee9d6f01ac75b4d13897619bc68955658ce619c45045563878a082291cc5972472143a7b8ce5f04fa09dc7b855618afa4e22aafc6912255557626380ef2ab1556e1de86711a2555662d185812815)))) (q (q (q (ReplayFast.packedGroup 6 0x2512341c487090a5082334d0cf1a6513b63ad907928f213b484846398b96369c2e585bf0b8a36a4854463387fa0fe49be84a90cce02dca10461987f23eaa1a2c4750cad0d061a283408bf7056c0ab8abe8be72ef455b81591479108603591f88813014c08d844d01110cde02a833686f31a6c8a3872104b90d2e02c802b22c10cde01581d304f2022a198c3bd0ce216043844321878a4eaa16cd2b72a150ade3069192844b17ec68841c9897633020b0c6490c8e2f5a051c0390811024e31d8019012635cc6878d4b083d024e00c8d051b3212cc00c809308d6343c20f853f0e2e1a947144093896635cc00cc019045e058425982250126108451f80a3039218f403c951f0be618543a884370a521a946fc8e251c42389c1f8802d090a101c32d86210d5e1ed44a087ec8393028c2108a3f012605842598225003208bc0e48df91b9e00b42fd84850452015c20387ad0f6e1cec15b808904e6379c1908e25066e3884198862505b10cde1fd87010dfe18d486885f08663353c6e783af074e0cc471042d99bf217ec1f882d91c42196c38d86af1e0a389a16cc2d90d390ade2108a3f012605842598225023604746a7958b1a7107260b086a50147108451f83fb01260584259822500321c0437f822f014607246fd8e1d005a121c69d8045056e38ac31a85f10c2a38b419b8dd104ee015cac582ab1aa2092408d80890e6e43b491d86f31ac60c7c6f443378392108415b8e2b00f21d4215bc1c9084228fc70e822f066e0adc6e84337839205840518dfb090e34ec2108a3f1c3a024c01684b3044a006413b91652b163542051c161096608940518bc51bf5028e2108a3f02c212cc1128619012600b40b0913b0f5a1a6c0e480a30842024c19b8dd10c3e015c12e83330db634fc7e74337884208bc15bd51f0c2a0d2a051c42101260584259822504fe2f146f483210695024e0518093147e058425982250e022f1470486a106f1028e0498d8d02c212cc11283370c66028c5e28d1a8393058425981c88147024c11782b7007e0584259822500320e9c1d6846506be028c31c91b521d6121c6b58ca51afa0ce46d246399b3234246954633866e058425982250c332f1470e4337866e3652051c06d08ca0d7c05191b503e20d6a19bc6a502c10cc616d938682c305841988337147e36520efc06903bd0cde0b083370663024c1984337866e05848b88dbf1c690cde0b0869f066d10860498d8c86f345ec705434b9c5a1bb47828fce866f55ec6df8e2e864b118409b8fdc856f37ec3088cfb1be505860498e03147e38440b080931c0628fc70883fb0e0215d41d8856f0ace08bc30a86b7064255da0b0ce170dda3c1470c4093812618ec6c840938e0205848bd81611b0e18ec1128093178a387431c8dcf0bf6006486891751eee1eec69c90ed1a21024e0b086390c7608945e280930d4a3744717827507da37a20e4c225178905866cd863b1b0e08940b086a1178a1a8c70e41618e021bfc117860b02c217c44a28485090e1c0433d8d2882c3182c00c87010dfe18c433d86a11ba245d43dd90ed1eee34ec0198487080a101c27585ff0d9638b202fc05f2445024e6c3863b044a0fcc00c87010dfe08bc0b08037012617ec0e4860b056e12145f088db11b2101c2f887ad0c3218ac31686a10cd238cc36b871a856f072430580930bf6058401b863b044a006415b832509d6102419087ad0f6e378c8a3873b066e345401f8477236a19646b880631c310cde02c8d22856f052c2b385730a1e0cda0e4c09302c2052c31d82250ace15cc0e486150a1e0adc35283379c2e13b45f6866f17b90ade7088e25090a13b45ee41c9812617ec0b080370c7608941f980190e021bfc11781c91c2212145f088db11b2101c33485f10f5a1a8430c869b1c421c6c8b386331b9e389c36f91988393024c352861d012617ec31d822507e6006438086ff045e3ddc69a869f0916344470a8be111b623643d686690be21c6c31986d71c31024e31d82250e02024ca8b8e12812718ec11280931af62f146988e1c812718ec11281c9066e0584049848717ba13b4abd8e2c8127058431d822503920cdc320814b084200641cf83ad17be48ec27686ed0f5a2f545f68bdd228e11e436084bf177a0adc4e0917506560d2c04d8093101234b219bc6ff2add07260b0814b0c76089400c85670ae6143c30a832103920cdc29a8bd2866f0cdc36c8be4866f18543808337055a1a0a19bce1d125e3f3a0e4c7010d4619ec7178de91c561c5c3788533241e3f3a0b0c63b044a0de46bd837902c20cdc31d8225084200645cc8cfd090a2f4423c85430d4a072469c4cfd99fa174c18f861124fa0aac69d4cfda4c62f7c5cc8cff1a1233f267fcde90de638725efce2d1a1234f25ccc04919fe182c00c87010dfe08bc2428bd111b614d429f85f117be18b436c87171c750de619b863b044a00645cc8e110c160de47098d5d09163ddc69a4d5d97a2352e29f87171c352e660b092630c76385c70d86f307da378a0e4c2ab0262072219bc16124c618ec112842100320cdc70b8d5d173234d46a584791ac1352e9318e1706f2352c70943798c160de25ccc63b1a122e647094d6197aa1afc5ec4b998c76089421080191eee0aac305847917b22f4433b8b989abb0cdc0b080490c7608946ae8d35055604c412481c902e2) (ReplayFast.packedGroup 6 0x41e468d886111510be600b8021001e0074170922707f204dc2ed824d09661adc00c89610bc619441fe80210bda39d46d9837f07020be443f43fd919e239446986710b424b0a1fdd0f706610fe649a83fd0c9e122c2f185db07f60fe45ea859b078a41bc0f6892e87fb0ff447f49358916193c67e85e30bb60fec1fc8131125f194423c469d81d24d8a1fec48b0032258434e892f07fa2f12497c48b19fa02dc00c8961113a160c1dd82070eb61fdc9c4469d8c9e2f7c2458cfd0c9e10e424094810bb60fec00783f91f463eb47dd869d249a1eb48a391d302563be2327c9350c9e24ba67ec3f919fa12aa68dc7091a660ef4446469d849a3de2245c69d00321c5c2f485db0cfe122a68ac5a126d5344633992c29a1f006438b4d059d4a09bc805469d80321a744b049198e2e394a35bc0190ade159c38b86b68e571cac384487f87ca0fa4170891890db11042268e928a63430c98143ff87f60ffc436887f0b5e06f42984cff9d3233fc750409f8206027a254d0f921050ff61fe83f909511bb67ed8fcb0dda3f6267fc43d1d5933f62f485db0cf9122e245905499f70ff41fc939691b7233c46d907d11c92f7e2f185db07f6005c00783f917bd249636d8924994b0f5c8944bdf8ca24f8a5eac5e90bb60fe4a32867d095512a62cd84a88e0312ec380492f925e0fec1fc8fa31f5a10f47db49198bd200741d982e3052123be48c88d7047223ba5e2c4c710b122862c1857d11412e663e887fa947f10e42a8486190c24dd44844971a0061fda485c88f26fe242a4b6d2a70fed259e2d188c092bb07e42cd90a8929f165c287494b86f60fba457c8d3115e510c42549498bb617b436692590d9525062c489218d86429a47bd3c325b613ca254c0d909512366324901e91030a1495a487987820caa429c59b269d1ece36c90c126091de61e0838126820e8417194c486570bbc1bd832a8ecb0bbc1bd83d906ad1c8687485ba8e03131c42946df87aa44a235bcda91b4e42a2341c32f03de0ca230cce7304de3e322e1d45b1f0513b63fb90792579080e0ac820289cb449c2d940198032259a245c9670cde19c447b440b87ba499219cc3e326dd09168e084f0840300e412241838b460f3c3b241338e2e3f0204fc3e30445006601980190b2a227200cc033013e04cc10081830bc6176c0108017001e17b41fc87010a7e151429c83ad073e006436586e31b3e3694a95906f03120ca41bd808f03c224946be83391ad5080604f893507f63ed46d4809f0266178c2ed8021002e0ff42f683ff0a7e151429c86cb1fb254ac2ca85790dc616b47ed81c327263d4a0c1c09f126904ce0fc889703f2176c2f6853f2a561b2c6ce409f87f6027a019c3fb0b8600cc04fc09f030604cc6c5843b0c31060e1fd8d8d087a21e46ca41338e02236430c409f87f21c82019c5c308720fec1fc892110f200cc7d08fa31f4a1114731809f0b761fdc83c9091026607c43798f8e8267005c0078940813f00cc1fc83fb1f42170c49088791f4a11147318fa3013e04dc36f409f80660fe41fd8fa10b8621e47d284451cc6080417d81331e3e055c04f888103e23e3a099c021001e07b40c1409f85f6176c2f683f9060a1b347d340338b86248443c8439002e1a0c21f843d1f6e39a44a48f95006602dc09990db23de1d6c3b18f230fee20dc2dd9091060a1b7a019c5c30d0610f4490887908723edc21f8e6912923e540108017001e007476380330916253c8f78779013e3c8c7a581cd027a102c3fb85bb0dbe252c17d95030d6e25b2205c4ed09ca1ecc205494f8b86248443c8683087a10fc73481371f6d102e83c84ed212217fc205448b8bd2176c240848b0cf63f0a4a4c017001e2522341c5c3124221e421c83fb002e003c7d68faf089639943418f91129307c44a0c137013d1a0e2e183fb10f23ebc6c683f9270a176c1fe85ed12821b2c27d86f11f66149434149418b860fec43c8faf0de63ec2490c5c3124224be1fd83f9125e3e842208fa4925f10ec2238fae924321e42e148d987f60fe47d5843b1f6921e621c864f8bc6176c327485d88963a6a35bc5db0bda1b341fe83f907fe165c28784af0296199c334c66928f11abea9493808c7308ac11683948c670f4caae45c38b86258431986198c72363c6c887011f8117261e082ef06f64b322e1c6330b7617244a285c307f21fdc3ad907909da51e486d90911a66052c05b86bb0cce15c44ac45c98b8617243fb875b20f2436c2458d328b9318cc2dd45c38c66170c38b86188b871abc30c83f90b8617246c38d8521511abe1fc8fa28d07178c2f686e28c6724d4319868307f21abc35b896d0e43361c7d58d850e03171c2e090a88d6f1a0c29f89608d5f176c2f684eb0d960fe435f8fa68d07163c34186af0fee1adc29e853512b24bec43c46838b1e1a0c3fb881d0e422362341c4b3124118ce49a86830966217438086330b1e23643fb8921a0f234cc1fc875b21b602dc33384ab1289236635b853512b11c06259853f0e022522319c96d129e165c319485d8d0624d427687f7103a1c8642e92fb0e4214f443c47218d7e12cc2c783fb07f21adc390897108f2190436c86f48d6f1adc2db485d8966151438092fb10e91c86a8192fb0dbe026c44047018b2618ca36fc85d144a248235bc59f12b91abe1df875b20f250cc86d469d8976)) (q (ReplayFast.packedGroup 6 0x1cda3e7c0570bf209e4015877b0efa443439c824306ea022a375c2b30dd512c602b84b1111d1cae38b82bc8ae7046c8ae40f780923fc2065cda910fe22a407b85731b7e032a1d3c50703c63b02065c0cb2ae2032c1d383ad06ae34fc39588870f9e38642238e008f9f1f3c22395748f9f221cab9472b81960e9c1d683571a7e37c2386d2e9095a1062218c507222d032e1d680cb0c8210c48dd8041074e46d41ab8df10dfe1c5c37286e70baa14cc8a746cd8b0216848bc85b7070a51ba2b9c57310fe22a407b88b50ade0e9c1d68d7d1b02088c3668b2710860f5c2d4876d042a063c44b46cd90fe22a407b88b50ae615bc1d38d7d1b02088c3e79305164d15ce43f88a901ee22d45ec857317ae16042d085b70fea41cc6be8d810f9e45e438683850d3e1b322b9c87f115203dc45a857301d215bc1d38d7d1a0636043e792af1b4a2c9c16c8221148214b437981d50a9a367c2848d568d9b16042d0872a8ae7019c43f88a901ee22d409691ef01260eb41cf83271af236046ab8301176d03de07b887f11de21fc2b980f71b5222a436688a111e6563c6f848f381260eb41cf832703e635ac5378d03039e355a366c093075a0e7c19386ff1b7e23cc36645739b5221fc45480930dfe0e7c1d68573065236fc28486cb11e718346c886a51b3115ce43f88a924fe564a07bc0f71b5221fc454876f0c8215cc6df80ca8ae70e9c1d6806b11ae079c9068d1f086103de6d4887f11521dbc1188641075e15d41d6857305aa36fc479806b1a9247ec47780b501ee10c2479c0cb0c82024c8d48bd291df024c1cf83ad00d647ec1938c831b0235e41808d5681ef003c906804101ed239626d88db8b0e4bfa46bc19b06b6098a469c02b00aa022a45ac09311a622d46d848d3812609ec13a8dac91830b7c05048b584f609c46e248af915e19c43378c06915f324c3398c109153195c6ca48a1812622846d88dbd060a3562450d15706060c1c6ad489d8c0a19f244cc06b23f5225e1ab8bc2912348bc3d78026911f015c9c8488d812609dc13e8dac910f1bfc309957e90ff0fb46d444319bea10c243ac69118dd21c63488c5a90d318b437148658dfe0e9c1d6835906ae18b4ac648598c7a54923e7c3a7075a1b541ac91448e034d3495f8c888d330ea41cd83268bf702a48f540d5801e033406a45f3801e034489945db8bf617ca292c00b235d0bde35982f6839313040e4448b8fba1f3a1fec6bf0b0e20e217cc4e525d902762d7809e806709e469b40218ace15bc2e6400f801e0b8c04e400f801e216200cc3d726ca46da007c00f013a00644b090710e02005e2698132801f00644b0800f013a54c4a9e82dd0065003e00b800f003225844b3848b07fa16da00ec3d90a49003e007801d0db6008200ec01912c2005c00e86d507ba176c2f182f88c9f1fd483983fe8bc70dec88c45db8032258426385bb0fea1fdc839875b12160ffe2d092ec80431b5436c83fe802f0b7404e400f813a0b7401085e3002e099c32785db0ca21b544578699124a003c1f693c4801f22bc2f185db002e099c328800f28b214f4050469986fe0d740f394588c9f1b549d8887f124917b626385e987aa557a010c5e9013a0b7400ec021002e003c00e92268bd3193c2f6809d05ba17a443245ed8bc617b49d886e28bd3027416e85e90bc6176c2f68c5510d2520434c486981de2302432c01912c2223c45a84c70b064012327c09d0bc6176c16e86510c9e234c3248fc88c9f178c2ed809d05ba52042f485ed0c9e3154376cf8b1fa60b0477f464f803225842f185db0ca2131c43f864f0c92221a327d4810d2241721fec7f520ee0ff2019c88f0066245a1fec09d05ba216446090bf12250fe627292f485f354c49bd8891006624aa101c14b0409027600c8961013a080ca3283f909661684327888d115216041de85b90fee41e41fe93030e0e199c44c8cfb2a55080e00c896105f2080c1fc84b30b0617a42ed867d0066242439093812a5e255405b8cfa85f3027444e420380320be41fc8203099a21943768a3f1271219600c82f9147e21c2376c01912c2027445083f90966080c2d082f9099a16d43fb875b147e225c47986b787765222101c01912c2168404e88a105f20fe425985b50fee1d6c101886910ca4e0443a4203914222744a2895911fe030c101452586f6491a04ec09d05f20fe435b80190bb617b436588d711b6257438b84d50a9611c429286ec91b7235c00c84d307f1235e00c8961013a07e417c83f909661adc2f485e30bb6008400b800f003a4c2c097813705c204d412686510522489cab181890a96102c4b388db1cea0f9418a48cf87ae46da04ec09d0b320f1400e93f107f2166409a880a84a301f48fb409d9a1e003c2ed925904a20272425d42f04de09f4806409da6160f1452d801705f2003c04e81f907f212cc35b801912c2178c134884b0c3318647c04889a9621fda443c8d725ee16ea43fc37f03520d72425c8cf0b4221fa17cc2f907f200644b0888711ca23bc467884b1a2a2222477c5e30bb61944007824d002e46a40508473235123961bf838107da178c2f686e5001e176c1268f811fb61b6c47748878032178c2ed86510bda0f144a487171ca61b94376487faab62392422c3d51089218687b90d88c9f160c019936710c1122e2c19545111e510c44343fd8eb6) (ReplayFast.packedGroup 6 0xacabc8f7e80573e740288e7100563e2c08e84451b81047622b8035246a3f5c2838d60805700d40f7802b00a239c401a804b1b463694283912f083a175408e8445089a3ecc7df92550869047601a804b0a0e4ba47e7912f00a239c402b861f08ae368c6d28a41032604742508495093a050c7668d8104823ecc3b88379027e3d420c9c6a51f7d00ae0288e7108ae00d4025801300563ecc0398507086204748978185063a3efc4958ed92a3904760258507086244bc0c2831d09421274107402b8026015c30f802b08ae00d491a8fd70bea1114520811d1f7e064c77f806f1ea20de43b8926d0861064e4108fd3032626ec08b8ecd094213420c9c115026a0d2c7668293052e4e347e7411d8c3e00ac08e4051844e115c01a804b084207948fc81eb1f163d44028806700da029477f8fb307e6347c0988fbf1d9a110402f80a9006229043dd8193238d115e01a849f1f3a115c7bf827d04e239c42108f8a88af185c2e940359b763f246de8f9d08ae00d424fc27f04f609d47388f7f1f1601048dd8d7b0c2e495c126824f00d60aa446092c727b500d66de8f9d1b763f246da8457006a3ecc6de8f9d1b763f2479591bb0a0a39c492b844500524e7c7bf4457806a3ecc6de8f9d1b763f24795843908da39c413f8059238600a201acdbd1f3a36ec7e48459006a3dfc92b85051b6909aeab88f50806b36f47ce8dbb1f9200d46db8e70806b09ac6de8f9d1b763f2422b8f8b006a097222bc4590edd09ae6de8f9d1b763f247958da30c3a187c30d8fb31f163f4c22c8d73235a20bc91b82d71efe3d442888e7104d61e8402a81cf027a0ccc3a9425b852646fc7e7411d823a15cc77f4035887236ec7e4827104a6015c222844d1f663efc01a8009000e011c90c8ecd08ae1dc434d825b0576490437644579e5636bc1208fd7093e3f3a01acda31b4a115c7e7803505260a5c7668813094204d42ea925f01c644b4280851f086900d622b8fcf1b763f241388f2b006a368c6d287f10ee21a6c12d82bb0a4618d634f8fd28a4718d434b842f0bae148c6c34dc58ede3e2a10dc10d043654026e0c76f1f6515ce22185729b7711ac32b44b18a563d42252d1751f65047608e8ecd015604ac25286a51f9d04760748da11b7639c4226811d0d4612c26ddc067025a11b46dd4dbd87da3f6a6ddc041014136de8dd8db58de63f5a6d9cfbf08c23f4a6d8c27f1ce136b691b8fd31f3a09ec7bf93a52b0d36ae7ed8d9f87da3e726cac89100663b346c8c9451e55363e0039102903f1604360881f21b136361bf86e6926b087c10e85611269361e20d841d09f3127424a84f90af136062bc851f0b7e15226bec00b000e071a6bdc03f228118ae31593a08a37169428d4d7987aa4822695c3cf1a5535ce0498fe081ef024c07b494182be250244cc27f24b92176223885c86cf0d9c8af41df807a077a2f1c3d90bc519e623b889880bf110402f465f8126447a24dc49b0cbd199633c866488c3118490d4d71812636da6b7c0931b75341e0498d069adb024c6da4d6b812637026b4d46d21550cee1e6833a96d70f345b54151806e054254ac3b51529359e30793bc92130f2448442f187560bc26b2c3cd250d358e1da9200870f0e1ca794d5d812648526adc3bd2835000613c80009ab34964a2e4d57812639da6a8c4c71a9f16ec6a5d2ef0fe935260b9855c9a7f16045f44d3d9faa0b04780490f8bd617948c148d58bd6179434a85dd046217bc11786e50ca2235436d8fff202e09c483248d5921e1a4482f48d191a2235434886e5253d34ee8588f8a9a733e8c42e8fb69a6f131caaf476b8ed6420a685c2711a1534d6a3a8fda91db4394aa14235846a23b2698c75b26fd34b62d191349a570674a464d29a0f24d2a4a8c5a30b0216da493c5a10e2524161de8d12905b0a1441648f5924e241433788f4924f19c43398950846b19c4493401f8462005400f8235038652ac0e348b184723fe2181cf711cbe3e1c1378f7a86033e047cf83010605229633888b091172294338888a86070c0ca0b46938d223e6216dc69305b522f645e80ef12211bbe3778f9e9a4b0b044884d23822e39ca68dc39706ad343e14b8f7a9a0713044fe49cdaaca273433789d499fb131c4c34cfb89762a12608cc111caa3d6c0ea8f169823304472381d31e6530460e881cf1d110386008800701c12f7e0ce83690dba0f3c8494bd785de4bf25eac3e321412f160cb82a097870f8c081821c94d71b0c41c4a3f900204924b3c6511ce925861e285951eae2564837495d8b3e24924acd449128a4ed24aac5ad2142003c11048f78b12057c47b4949832e522a04cc4491121025604c8095004525160558043001d24e61118935872e083a469cf7d24e212aa3d7c32d1efa15c2051c60311a61ebc051492f80e6440a495cfbf1dfe046c73849258afa16da002d479000a436a48bc4db0b3e145a489c1a3035a035231bc63705ae0d04132465f8cbe02bc23f400f801e41fa190c00f0641242e0078a6a9213003ca6948ff801e508a479c00f27fd23be007940c916b003ca5e48a9801e4892450c00f27f1225e0079402911f003c69241bb801e06ea443c00f21f521fe00790fc8f9f003c8be45f1801e17c2011c00f004517e6224949a810b01540e9808484bb187c02b827900561f3c12e85f906de022a2fcc5f91e62))) (q (q (ReplayFast.packedGroup 6 0x92412683130baa175c882826505220d02026c611055a14341258009000e0c6c1898269220a177c148834104c500e60008fc90c3e371201bc0011f9200ac7d480391ce200b401b90ed1a3a120438e910d0bee19240268fbf090e1a8c07d8ecd1fa63f3c159865d103219fc7eb86110d86090c7bf404d807239c401b80011f9200ac7d4802d21da347424084cf1fb500de01c8e7100023f240158fa90f7600dc13b86451f161dbc9cd8fb2806f1cdc0158fa9007239c40168fdb006e0734045805700aa01647c58f5110b23eca01bc73700563ea401c8e71005a00047e48643010a3ecc0268fd30d463efc2e5854f0a563d4402a8037011101360158fa9007239c401680011f9249bc77f8053081202240268fbe810b1eec0158fa900724e6c73840518b963f6a01ccbd300723e2c0008fc9010a3dfc13d8f9d246e3f4c0f88d1f00a1021601c8f8b1d6e00047e49237026e01960288fd280bb0bd49a4403980723dfc02e93a51f9d017601c8f7f007e00047e4802b1f521a947df8325026e347c7d980a100ba43b41128ecd0556038ca918edb0491017603287bb244500e60008fc9010a3ecc01c8fcf0d4a1a7c6d9403980023f2413880851f6601b401c808d1fae1dec12991fb1e5603147ce921f1dfe017440c80a2818b00047e4802b1f521e843ba87b51aed02360158fa90e5247ec795403980563ea401c80011f9209c42fb808c813300ac7d4803900023f2413885f70f760236876910d1a3a37643f88243090213ac149867305f61b0c7e7926b1fad0216032802b1f5200047e480851f7e04dc911803904e21eec3e0910d0efe1fc43c782931e5d02160158fa9007200047e482710bee04ec4dd8131025a3b3477f91f12392017a024ceb91fa500060008e71006b11dc32b403385660b92000cdab00023e2c02b802b1f5200b41398033006a1df439c87bf0116074c7a891b3094900ce0198f7f00563ea421c843f1f6618bc9d0403580023e2c139805700563ea401680350f5a1edc8a3873b011602240e681d3022a02347a891b31f6645bc2888ed4806b00d47d9804923663d42024c0331efe00047c5827300ae00ac7d4833523fa095c31282bb1fa647447e7822527ea3b3201ac0331efe00047c5827300ae00ac7d4802d1b4636943f9878f23323d4415d8333010a1f0439d80350116022479581cd022a012409f87771fae17fc88a84eb03120c641918087011b00cc7bf80011f1609cc02b807b1256028c238862a810f01bc10d81c0810b00048ba8f8a806700047c5827300ae00ac7d4802d0c0602140198f2b010e1cdc39a90ed221a451c6af824324960a4c17e82ff01323efc046845f094902367eb8607052600ac7d4924d090237648a3869b00023e2c301822907e2368477f80a3011a3f3c11282950cd63b3409a80e322163ecc314878f22de1c6c15f84db0f4e1ac2051cf8b1fa61bb4922409980563ea4926848100023e2c02b802d112217e47668fcf008647cc3758fd322ca3bfa043c0011f16015c0158fa9010a00cc795827306c600b403d8337011602247a881cd022a04fc8d98fb3010e3efc4958d95001a007c6f085110f7645ba043c02b1f52180c23880870486492c17d8fd7211a142436840878eea1ed476e924c810b00047c5827300563ea40168439087e11247d98fbf0c5e46cc7a8908d1fae492c3ba87391fb60214026c5cb006f045426a4035887e00a2000d243006a3cac0158fa9009a39c47df8449018e028c7ce80011efe026401b91e127ea3bfc76680530152121c043873721da1cfc20380c50ba20542063d1e11255028e0268e7122423d4402a802b1f52112404c80351e5600dc043873721da48ec08e4099809a39c401a8f2b03aa073c7ce91211ea101360158fa9006a3cac01b8da30cbe01ac7bf911d0576013476691e11dfe02a41a28fbf090e046491b8fd30132031c14b8fcf244210e423385fb1f6502663a087b10d4248bc7e7843924410136035809923c2013204cc4752731013677f806b1f7e01342198fb2809b00d47958631009a11dc8468fd6809b00ac7d4843b24761eb48a391d3246e3f4a01ac0350cf239c201ad2431f7e00ac7d48da300f600b422480351ea201540268f7f24a203dc9318f9d00e23f5c0e9892b0bfe021c39b90ed080e12142438fcf1a123b32026c0351ea2490c7df8dab00563ea43018449005a074c13c81e5066e028c7eb873709d643b488685f904b6450a01ac0350a2218c403a804d086e3eca026cda300ea03dc7bf91211f3a18c4a08804d027e00ac7d492431f7e1124016807b0462016404c8d951d9a24ac02180890e6e078c6f041e5866e09e43b940359b7a00d208ed5391fad00d632b803508c63eca01ac43900563ea433c8e71005a3e743188059006a54fca088f5103a611c449591f4806b47847ce86791ce2013421c8471006901366d18da504f23dfc0248ff329de0b4c18c909a806b39c402c802b1f5200b44958423011100ae01a811d005601342368e70809b00d4026811da37a3f22026c04d023a3e2a026cdbd04ee00ac21c80351f3a09747bf804d03ca3b3415593591b69013601a87350d36485c3798f511fae04fc3de935920e201320f2c0570872009c2348fbe823b00ac08e8fd308d23efc3528dc31f9d0476015846900a31a8c7df402b806a48d47eb86f3006a) (ReplayFast.packedGroup 6 0x4a8c35f915288131024a24818f0b1e07d429f83f30a7225a428d85a5052e1f92204c301117d101e18088bf06f307ac44d436387ee0fcc36c851c8697162c4a143418cde34ca19bc1f712d20cd62d4831a86434a5c3ae426b864209aa134c72304d10c0629c854506020c9443e431b8b0e0c6a192c5a707ee0fcc36c83210a290c0629c895b0b4e0c04190d0e1107e431218ec6bf0b0e13ba18dc3f107ee0fd435f8319a52e157a180c3f707e6065c28b42698fca09a217fc07d06e2077217ec3c122d50b6e27a855509ed0a9e1538d5685a716ec40093788593408c756827320190afe15f9039087e411a15fc44b088a40b214bc3f507ee1c8a135c5550aa609a636c851484bf1aac865908284bb079491e80b484b7010ca83818484af160495492f4824b192403e837725a21aac0ed812505060a0437e86fb0cb61a3402d860104bd090e39787830e9a192403e937906ee4b4414b8282848306a49b981f301fa040404c42358e424e8a119c131051a02d2118c3a1217508be406880f20e641e4a4942298252519a006c00d128902560068094844b0034489421b801a25520f7c00d12b107ae006896083cb00342f940d5801a0352007c00d001d07060068320837700344854193801a24220a8c00d081d04ee00688ee826f0034ac4411d801a22d207dc00d115103e600688a081ef003444b40c7801a06ea04cc00d110d022e006887e80f300342f84023801a008a02fc20904160e5c02ac5610441013636e8000802b0f2476c400d802a17ac2f285dd046208bc17082e30d2e015400688dd00ca01e433e8653011623d435084cd1a0a3de2006c0550bd6179400a82e10d2e0b8c2ee812d0cfa017c006804d11c5017e11890671e263494808400d802a0b8c02a85e5046217bc00683e507b208d43728d34801b005409b800d00aa0b8c47a81310bba17ac33e84ad0aea017c118822f216e0fa47cf8f8104da3e32006c01505c617742f5867d026204dc47a84ab00aa00342cb841d08de026202fc5dd0bd619f42b480f680ab17ac00a82e30bba0fb41f583e700be19f446e80f9026e04c402a80f7216d01562ee85eb0cfa08c42ba80c700a903e62ee85e5046208bc4b340f78aee33e4063c4ad11e9031614282c8814739f48038fef04de3a4204cc231045e3e04046cfcb04e23e32045c231045e40447fc826f1d610226136900c810b408c80382711fdd01e6118822f202a3fec1378eb280cb212ca178fe704ee3fda031c3d50b0234da02fc5670ad242da02bc4c72ab5014636d80008093160487b92bc80731b640004037a53a431200ac01512c5006e0a38578802b00541e183c507820fac1f485dd0bd619f41178fd10ce2222c18088e8802b012402b90b70ade014400a801b27ca22cc455803707da00e202bc5ef0bba17ac02885e503f6315400a804910aa015c1f688bd1aa5015e0fd88ab006e22ca028c0150bd6177416e867d00a207ec4528d9680a317742f582dd0cfa012411890b700a2237402a867111f501566b88dd104da37a2028c5dd0bd60b7433e83ed007238bc026c6711199005602680490426005400d810b046208cc16d404d8426012442a85eb0bca17742f78c55122203bc6a08d43216d01262f785e507b60f6448783e711aa234201cc5e50bba08c46ed8d6b04e2194471440378bd61794118822f0d2a1a4401b90b71bd6374c1368db8806f35bc6f6826d1ba900ae7808d231d9d00a6243843b249a47240314027827a016c38c401180b602a407c400180563ea40008fc9002210e421e844708963ecc7df8e71004e1dbc1928d3a804f00047e4802b1f5200442258e71088e3efc21e8fb3004e0c947bf40279b7a3e74008843900563ea40008fc9088e3efc21e8fb30072112c738806d0ede04dc7c591ef1e561e843b8869b23fa09aa008c02b1f5200047e480491ce200b40148fbf00221cdc8768d1d2b2247c42408fcf1d9a007e1598680802300040158049006e00a423c8fbf1f5239c401680111f92102477f8073003e015c7c5863d0099007e00080370056012401484791ce236f47ce8fa91f9222647a8852b005a00447df84091dfe022c01381cd03aa3b3400f8d9080533f6c6cf80491ce201547d98059002200ac7d4802d00be022c0e680011f92187403287ad228e109c288803700a2132c2a580290de63cac2848fd680cb00047e480491ce200ac7d4802d1a3a1204028c0491ce201547d98059002200ac7d4802d00be022408a805109a5017e0008fc900aa3ecc01580491f5239c46a3873480ab117401b404d80aa12c421b404980023f240248fcf009a064a024c03700ca4e947bf80491fa648dc7c5809900023f2401b84651f66017c8b68efe809b11cc01b404980023f2403c8036802300dc0008fc900223f3c0248fd3009a39c403cc6a300cb11cc7df404d80ca3e2c0008fc91b46369413f827d1f3a01347bf4065800201947e4404980023f240248f8b00cb09dc1388e71274a3dfa024c0011f92368c6d28049009a48dc7bf827d1ce1004601b80011f9200447c582771ce211cc0c94011806e00047e480111efe09f4738923708e60192008c0011f9200443a88634809300047e48f9d1b5a36c2008c0011f9200ac7d48da31b4a0044003807100d601e477f8e711f6609fc7ce923f010a0aac1518ecd0c6e01241124085a47e)) (q (ReplayFast.packedGroup 6 0x23244ba896f08a213c449487d90fc61b84992417d88be058c0b7814b07e20fdc0be84f10fb21f8c2048171026a108419bc337123d10860b8816302de052c1f98917031e1084233c423126905f609a896b1186114449186e102f9117e09a83f707e6117c4b5896f1186251c2cf84090412017c1e5818f1202145c871930288bf04d42338975129a231c24280d10192117a242c13507e20fdc9958209123e0f2c363890309de4544950446792ca167c1fb83f308124cac10483cb08ce1f9428b818f00be0cdc45b446787e20fdc3ed907909de1b1c48d930311d5102605b80d7128623f41f883f50811117e07d8324881f0c6c02a840f08be15f42bf894688bf015418d840f0b4e117c3fa85b688bf169c0fb83f707ea1e92229c4590831103e207813512e9103e2d381f7026a0fc41fb83f508a6425c99592050af602dc3d287cb04d2240c207894c88a7169c0fb8391063304d44b58319123d0cd610783970846087449c81a7066a03ea211c101084511469b98297084703f4011442187ee230c46d88b687231604134431b80aa25941c8858106350e4609a8975026a3b6c48f8337276625aa1bcc3e301ee087219bc587090d0c661f883f707ea161c363831880ab015443b429782024db2134c3f707ea07dc769405580aa226a0bec59f07ee0fcc992829721c20e449a8405586f20c04134805480e3160447690d880ab0f140cb818f00aa41bc2cc8325118501560cb88bf031e065c02a8337261606648838071038210844a34055878a05f402188c3041e0f7402a43378296063c0cb81990b3e108c88388c31092166492c880b116e02dc2288453066e16ea229c7f90eae0bfc456445187e20fd42bf84bd089f16dc5cc848e884701c40e0895680e3063c009807300e2108c0c487651245108e1f883f30a0e3e82210c57f0635103e33b849286f30c0444d859f07e60fdc28b90e10ff216dc2bf83790b75101e36c840686f3131c4a1930b10ad0cde45d930b098e212219ac56d04b909a61348301826a257a134c26909d6144418042698afa09a2180c13507e20fcc6c483011b050c961ee805523550c868e085b2860311642a44135860204d42c38964826b0c042758135063625cc207833706410c6e134839108450a5e1fb83f3052d0c0609a830108420c6c49e89692766496443e891d06ea25cc36088df07e20fcc041864d08a612c437e431b88420de418d8335089e0c94461444fa766496422783f707e61b64211851507ae1f8c43388b710360dd499b444f864a2322210c379063604d4451832511090de618d8378880f0dd437c4335826a16942d48321914607ac462431b86420c6c0fa833504d10d8e32386f4866b0fcc13588be86430c6c36c85a503ea0c04a24818f06420d8c2c787e921c21f1c41f8335127e220c20384cf10bd101e946943912290cd61ee82d9000109a61fb83f307ea169413443218b4a108218dc95b026b14cc4ab8135081e259209ac89b064204d429981eb261622ec4a381f70b520c6c4a94321864214cc423885b03d621240fb833510bd04d609a85330602226c2ca9277235602dc0a58407096e24da203c3f107ee0fd42c284f10fbe1f44249866f08bd04d62998301080e04d444f889509ea1f7c3e3844e826b0c8429983f107ee0fd42ca9277235602dc0a5813510b61614247848b09e104d61808481078a14cc24683f1026a172c7d14135a4ee16542d581350b99113e1f883f3089d101e18083f107e6101c3ef87c708a2119c227892c88cf0c8418083f107e64c2c227885088a3101c3ef87c706020fc41f9844f1129101e299840709ea227a203c3210a66101c4a3930b10b5101e2ca91ab02960c841f883f709e2161c4a9930b10bd0c8629d853308ce12e41908407128e21cc22887c30fb60c744a94407864212e429d853307e20fd4203887b08a21f0c3e68485113e49dc05b848f0b1625ba242c3f107ea02ec2c6848e880f0fc41fb8585094a1f7c278814b252613d4203848489eb0c7445344a5864212e429d83f107ea1f1c3e88451091e02dc05d927710c50c8625c84670a7614cc18083f107ea24b443789370b0a24fc190831d112a1f7c252927689730c0449984670972250a233c53312ae119c2078467090a1f7c3e3853b060224fc44184cf898a1142242c5890a760fc41fb84f102b2220a18ec3f107ee0c72233c89b0602121423384c5127d119e2429277016e14ec180893f08ce220a242c5932356052c838853b07e20fdc2c384f10fbe1f743e38831099e12142288876899f0c04a5284c511e112c63d48822894b1f4405b848e88430fdc1f98420893f011c845449d819615e220dc42f22061754003841a891b44bc92f954e890f0fc41fb92bd0d8e454a242c30112650a5e14b926088a30fc41f9807f08a10136199804c88eb1b9c000446780fe0fc41f9812708a21f143a5444f8c8e113a22fc301127e12dc1f883f5091a123c33980b70ec2241a22bcd8f083110ce2ca83cb0ec2003483744318d8623da026c6e70099108e1fb83f30db24b642d2876888430a5c3f2851688134c0c33b88330fa2124a190c58f07e20fdc19044078b1e0fc41fb86bf09dd0c061808407119207aca2488a7031e14fc0fa896f0b120fdc1f983f50a7225cc2d287e70a35101e203840f08110c8635f83212745103e2c783f107ee) (ReplayFast.packedGroup 6 0x28340878493022221d478a456983d62c4a2a4c6c10d7e3272282d19d102d121e06d90de889f430c95e43f387e6121a210c25719650fce506842105ba0fca210c2dd0842113c5064421941a131c16e856903ae141476d85490b0210842dc450585ba14122b4c1d7141a033c26385048abf094426740cf8b36437c57f91ab019e058c07d83788a0b134c28245498b462e1a291c64906e61bf2249c493170d147613f8e8685530a8c15483b28a2f0ef418c45158db6559a286c5a30e6642fa243c717090d14163408fb90a0319bc3388c2c89eb0dbc7af41d783ae33b2277c0a51ce904962628cc880ab0154092402780aa009a008c0550021001602a800484b3015412c44e780aa1c7a267c0550fd912c602a880484a3015439241d7951e075c128448da43a070a128c251141a0b742274251941a2c4c128848d094b043c43a8111094a2e1a246c1fb0b5a0f749da944927ca002405892cb022221d46cd82fd0da63c9c0ab8c9687131a440c6c66f097e06343548389070a42020ebc48d04a2133c5068b87096249dc06790712526052c2ca83d70b5230d49248cb317ca01f41bb931503ae325c0c7819304c21d92258d07124ee02dc50684b116a22d041de8671260e1e1c3c4855310661c22267c251141a49dc05b84cf097e335a267ccd70cde2f9403e92d10e9e049a25cc07d0c9239a2258c10f022221d4252cefd092703bc637448fa4be44bc84a448d83d60942245c58f2555121e08888751fa909461288cea889f114c5894251951e113c6768251141a121c1e2871705ba53342d08e7300fa015c5d0448785ba10242c08ad5098e16eca6e937b0fee30342e48c18890b437c3d5816b019e04741bc445f880201fc323845488a74f0461a4451a7da1b8a227cced141a2a3c26380550b4216042dc87fb0ff21d343c1872f0eae1cb42f48125175d10863fb907921b2325a207c3b91a2510262d0805687eb2f9411c8c9684a3094467543f399ea28946508c3d262a2fba140c3ed1ee509461fa85a3141a0fcc1288a9700ae0b7452c425187e60b7450683f307ea10241e285a304a216041eb84c700ae556480285b922560a045d080e90daa1fd434383ed00fa41dc739943528d601a460c806b217909461e285a3187e131c1eb8bf104a203a420787470e9a41dc83987fb28a250d48419305275e24940c78cbf0d0e1b546708cf10f56533c0b590bd04c2008a207d379277202dc86f8ce088130b742d18a0d0812168c50680571869102658d936b187d0fd650683f31722168416e83f487e70fcc50643f785de4b321f9c5a1081210841fb907107e6114c22787f520ee41cc85f9451081e4c14633818f0daa344c00e83b9189110865c8806316a110262d0842107e611442c0944315ca131c80285b90daa1fd43fb90770eb6514420792ab031e1022210caad1722163c210424586f60912229c63314d11146a218a68889f16042d084c70b7110862f68b50881f42fca1a8c5288130074624428187ae16042d08ba1098e01f480285b922561b543fa87fb20ee1e0ca289435031e30648f2835d181a094c1dc837105021a7caab43f78b420fcc1fa805728862ffa1fac05716810fce5c8944318f10fc636d8b6887970b541ae43a181063a2a1cbc6bf259d0e461778e7e84c74cfc1318075220d0e2e324932d06e64cba1a5c01d2a4e178a19ec6710f0d0cde95290c325e90cd6260945e86434d1c41a431da0f2358a18cd2a521ca2492180c05b01e21d6c83c8055077e163ca3c8207264604f4017873c848b0f0417792cd037508364b893ae83771d9c41e930528a206ae36a818f003905f6309841680ab0154180858303ea0fdc1fa85a11da500361ee85af001a102a06dc0cf01b6008a0b9c20d23ba0e641cb80d101920c6209ac85301b2166c57f81630669017e02f937102de058c2114101850a422202ac05511360c044b2895b02e621dc2d08135276216042db87f70a6e1f6c0be405f83564dbc9b8805f07420e5c080906f27ce07920b9c95b0b0216841f883f707e60fd40b98ed30b6e0e2c3fb90790e0e09149858d831b1211646ac910f1aea494c0dd8d55060e22da122c5810b6e1fdc3fd87c70fb60fc41f982450376212499c88b90a6a05f2122c14b048a0fc41f98d831b12141c22c885b267224da18dc96d0b6d09a61218d3e848b0fc41fb857d048a24920ddc5af07e20fcc20583dd2ac602ac11081bb008e14ac7d0400d801a08820bec31d118505ce1fb83f503ee168c769416989ce06d40b48c7e826b168c1c840559136015418d817d026a257c0b9832110ae0d2c4a1859f04d2558a0b9c32102e205cc09a833702e605bc1a583f107ee0fcc1fa859f1da6360c2298d88866f0cdc4b54321826a0fc41fb885f12a625d425e859f0afe0cf40a5817312de0c84278433d826a25d42bf859f097a0fc41fa833d0b6a1fdc3e6848f017a241c1e58208867b04d44ba857f0b3e09a625e83f107ea02dc227417d8636015409a817d220208348ee8399072e0344064831904d20d2c4a9857f12e909a605b813507e20fdc1fa826912ea2534463890303ee169c33b87a50f96124a134c59f04d20cf20d1c1a3035a079219ec40911910c6619e842301f608720bec0550636103c09a817d0af6154c2ab93eb212e0c644ba417d826a0fc41fb83f308be052c0b7816302fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41cc1ff82e317f51c6e0bd871a8e3b0b84637471b8b4215fc25d93af0bd21fec397871b15ca0b7456086ab15a91c6e10682e105c62ffa38cd29128722b6a383c6e700711ae61eb8bc48bcb1b64a9e426980fa17920bdc26902f62a1200bc3a3002d09a635c817b07461c1c38c85bb0ff609a4502471984ca30a2383c17b0746168413285b9140a30a43fd824317b51c164a886eda1ca0cc234dc33121b2301a33fc2390535156e2ad8ace87ef41e46188acf26960fdc60345f38d7617ca0bdc17b074619fc0bdc69b0b5e027c0bd469b8dda1a6c51a46ed89761a6c35c82650afe168c2dc87fb0e5e295433992d114891b4e4e68fb88d371b4c37684bd0d361fec3a6870527722caa382c17b0d7209943fd874d0f061cbc3fc87570e5a1a6c37684bd0dfb0aec02a8b1e8ddb1a6c35c89ae8d371a6c35c86298b621c5c25e86288dd719bc61c469b8d72168c13284bb0d351b961ef916a8dbf33a49818c328da716849d746b985c205ea358c72f25a11aae33992d082d70f14781816b03c91aa62d089048d4b0eec061867309761a943c593068d4b15fc3e987c9262d1a7e1ea8f748be716849bd831926962d8c5be8b5902fe21e22add2ab180d0c8644485ba853f0a1414f41c982221c5c7ea417b82f6318c33d857d19aa0ffc42187d30a6a07242dd417b8976156c34f8321017a31cc2bf817a86431a7c2ad85f30642278a34fc55b0be60994601866f0b761fec39792d117290c8619093028d37273c83e8a108d2b02f454e465da4b2299a30fc471235117ce17186810b621c5c0888fc12486501a2edc66f0ce62d122e8c0bb017a2b422adc57f0bd1119e097840a867f0f4419f4423898e340a1d1c4c70be50c8e19185d085fb0f6417e404d8a22013219dc265024908a60338228810f0454043428b86d60cea144c1cd0bb5087e09e8010835f0a24145847e82f741f498186770ab64a0a0b4c5af02d205ec06880c90846031c10f417b8b5e05a40bd8467018e108c0d7417b879205ec10442238d2227720d7c223074606bc49c45f99ee617f47c7426585ba0992139cd3d1f1909960438265137e14f42d886571a0613547db864d13f90996132865f010e14d430f42658cbe021c1e182730d2a186c83885f904ca0f961ec894a84cb099432486311f9509ce2a883c30d2a186c83885f90d3e04447ea83e504e6197415682ab08da12aa1f2c69f07ca3f04350869a8d3f3e04046c61908ee023234dc2ad1fa10f966d3847307ca357430c45518b62154234bc0a71e5109cea2c85c3055a0aac32e846b04e612ac2f94695938225ec4e292fb132241c424889bc8c4b15fc312467b8d221b7a13ad0851369021e16e80870cf6197c2398274810f19ec29e867b0cbe1a54043810f04ea10e424082931ce600ac15584a11f023eac6a2827d24863f2a043c67b0872197c34a8481078616c41ee840b098e3f041f783dd0b5e07ec1e18293282636a41109377267e021c1c193d11aba444c30c93d48cf7131c2d884d50cf51a56263867f8b62134c33dc65f1f8119e697a8a7884a303b407582508cd71b0c5c7465f8b621c5a32ec47308e25162329c5612389147625e8c8a80bb06dc02e450381de31ca13ac4c71f810226281808904ea511a044cf7b04da3e1a042c085011209d413d8fe685930b2428e8e9104ee401a322cf790c8a09ec13690088c8b406c1389000811302247fb46438baa1ee2139cf931cce09cc7c2463783fa442231ac5810afe2a2a319c0ef146918ae2f48b208b6b024c1e182a324cd0bfe0ad82ff0b6917ee2fd8fca8c5316c49ef4625897617a22b1c5632791187e2d88d032a19186e2d884d30be63f0230bc4170c26359a100c2011f01181e97a8cb08c074bd465d4601a7861d6c3fb89248bff0c8495145fb887a3ed22fcc0a70bea3cb22fbc041237117d6697899f1312055c4f645f3897628122f8d10f0c1239d22f7c5a32815147628e82c88bd711ac23884aa8bcb28fc2dd44f38d7e13ca2eed41d0cf51746049944c857f0afc67f41af8aca02d20d2c1af0349172625e8a848b1b0e8ca3687ce8b131b6c5b541a5834a008a248c4bb0afe1afc3379149106220cc41a87dd0fa21f4c2d9855b0ab2124498993b68ae71b0c97a86db06d24a6a19fc6db067e4bd22b4c3ff098e551a140c37304720a022a4c03d12610bfe89282fe89c749ec3fa44a583d6152a1c3c6c30df9098613090bc847f439c1c3423d847a08fc2af44938db62f2a1fcc5a107f1114e1a986b929950fce1f68ffc85e319cc35442cb876e081a092cced059604942298a0c83af17648f4412585ba04942528a0c824b0fcc16581d7141a0bc42a28875024a204461a42f183ae0fcc2498545019651240c792b7276a0f741658a0d07860bc42a492b70b5a07ec2c993e5016602c427185788a931524848882b106641cc3cd872f0ad2314c6248515218d15a63488569100642cc2628ca885e316b42c993b50a820f0c1ee81fb27ca02cc05882f1076515a65f58bcb2546430c4014493859628341df8875230e335a165c3f303ae0b2c58993b326a64a4c838814b0a9230d41de86710e0a20c43cb8c97265a2f92165ca0d092615a458682dd15aa2b041de82ca8ad30fcc24981d726a60b7464b8c35262a2f9212fc69104bd124e1f9856916260fcc0eb93b326a61b3c9a993b30a92) (ReplayFast.packedGroup 6 0x4ca23bad07118151dce00b8a648a2b1b9c28a80008ee3167c54747198e322c4a3b4d54329f61fd23b0c5b10a9d1d4e37092910fd64e9a37cc6c10df2206c40e87e320f24a52385cbdf0f3e544a112c22501e6035214dc3c51e1909f6385829a8187030c171930b05c209f46518c0f15ea312c6bc8bbe84ff468c257427d81864c2c17082e3162a30dc6778c7117ce0edc142909f047219c495941cba5c20a6a061cbe701860b8c61b40c385261a0461782e1039609f46518c9118960ef4061930284fb0a4c617868104721c5c7fc41cb84964634a7f92791e8a49d482d8eaf04ee403a005c00b000e072a13cc27f04fa09e413d8ea684fb3a3413e901c84ff3fac7fa827f1cf51d4603b81c28e9f04fc8b4474b83e6026c2a34747a6020e1a2afc3d70db225220b3c3991a3503ce17a816725b903c607980f10abd12b606a84ac8e83359484390848e7f0ddc46c462d86f60bbca43865123aa18b42f1455587ae155239ec3bb26791ce6638825517cd1a4e8a686928e6f513c0f947158dce51c400046d18d22192494744af8bfa4c6c257443192824b9c21844ad895612b4209847d00450d8636c929b2871099e1338360841705bc10541a3834607ca244c6910912200a218c3b729ed05d6368911a82cb05940ba802281c71924071422d89b610c2115c22b045a1e8a319c63314c91b962d286d9214a438c95246dd87ae0ff234dc6c1077200da32ec5a50db24d5485245f3877e0ef450d4219a0ea08622c4c3d70a6113ce26d84f28a6314c496c4363a18a1b6441f872d06c5063625f818c8ab71a4425445558b0a29aa244c8410f2220fc3ce858887ef2a0c0408a4a87370e6c14693f086db1b642d294390fd6429214ed3cb0d221c520dec3b72641063696185532571038e35384892165030e1ea93328183030c0608716818703045448a990cde535406082bd05c6262a060ca9301821a040618a530ce2365c071818d130a4ff4510859524ee0f140f593f11b3228cc05683ed28863e5c5318a43262a0db453886e514ed063633883bd031a288493b81eb016e28cc2d4878705c2298a0c6c2e114c635e452140e3a77e294a061c0c10d022a4c9ee8a9301821a040c680c324ee07ac0718a55260620cc397866f037a25e425f92d1145106f698188330f1220ac83983bd016e19bc98283ed10120a747cb8e6b0de209e4851897a818719bc061418d8cde063493b81eb016e0b840de83bd260620cc3c4930714c906f6337858b145629342d49085234e20f41dc9079149e1c0c92c86bf14ad063651186af14a9030e0728ec9018602f405d8a1a818725dc061897c81832a14549866f0b160b8c16e80c1031a49dc0f580b712f24ae4516418d95260b8c06082dd07ee1a440de94e5031a286407493b4837b25dc4bc83bf068251248d3882b0b4a41cc5068803037a260a1fbc97f29ca2872060c2dd152619bc2c582e3018249dc05b83f7097e4ae42aa88330e5e4b4451d45558cde162ca82870314be1afc32e43f78b5219bc2c5897f234e42141dc883d130241e492c87030d7e26220eec69114c903060608a1d288625da060d4e50b5219bc1df83412842469c4158835018221ac83b873128a2306c10f9478800b04f400241db98d60cc45fc4187830e1554aa841ab898e276a038c5a107a21b840ee855522f1005e0b585f302f605ac66b95430fea41cc94887f720f2005c65783ff06620fda00bc16b02f6335caa187f520e616c403883ff18d60b8400b407180e206ac0b5817b19ae550c3fc87570fee41e43fa90730b620ffc19886dd0ab61a6c16e8c4513b62eac03e837103b51b7617186dc8ab70dec38b953a80e305ec0b58cd72a861fd483992910fee41e40388afb195e427c1ff83f798260b74626407182d605ec66b95430fee1d6c3fa90730e6e01c4587873907fe0b74635407182d6550c3fb90790fea41cc1ff83312a861fdc03883c106f60bbc1fb82dd259a2b7a038d5430fee1d6c2d0855b00e24eb416e8c448e6f550c3fa90730e6e0ffc1708c6a8e6f550c3fb90790fea41cc17183ff06621b761708bf8835705ac0d585f38b02336a0d5c1ab0dba1ae40b595430fea41cc3fb90790be51b760bd816b16fe0f5c092912905c21a4463341aba88a05ac0d587370d72550c5c187f50fee41cc83c83ff213e2d2c16e8b3a835751142d0816b02f62c340d58b7e830f0f3c36e818683bb4a440cc81dc8be72e0c96c86d9070a17cc366473b8782252a39ccc3126b62822038cb0f00e22bb239bc6b9154d06ae1eb937b275a45e41508cad0356323a38ac76d10861c5239ac37b0c4d1cce03e94948e5306640cb89aa8e4b16c42a5462985461a621c9c28d0dc908361068bfe86130e4c184461ba31253f40c444f58dba13d20b5c16b0c35077637092f883b7076c0ee461b8c52186a0edc1db0e43052c0c783248c3716c438b861a8e3f41cca1c46b18d624c8a38ec6bb25d6052ca508ab48e3705ec09246b1870a4b62355c6b10ff508369818c7882d708342d0857f02f61aac0b584bb275e17a43fa90730e364a441708c4e8e3712ec2bf85e90e3905ae14b85b102d6152a355c17b05c216849d787fb0e5e12ec2bf85e905c61c6c35c8b350d5618aa38dc4bb0afe17a4637420d8e360834170857f0b3e16dc3fa907307fe2b82106c2e10afe167c2db820d0fea)) (q (ReplayFast.packedGroup 6 0x19ec2c18aa2853b0a7422f85e4853b005c985829d09c513962be8768896b0f4c8db876d108650e214ec57d0bc9080e14e8a1e80c7018c171833a80c706ac31280f90356018c5c384b507020f041018c2d19c2160427286ed016e4cac5864203986a0e041e086cd0776160c2d181f70d220ffc4229425107a0b9c0c7875b04061cda25ac1ab00c612d2369d30b024912d636984b48ddb0eec14283d303ee427c4158833106a1e8c3c4873105ce356ca3082048da71e2c366c12526162c4a357d30d21662cb22ffc7890e790bc69bd8afc85830f4c2d1857f09764ebc2f787f70ff61d6c83c872f05824e041a08c1d287e2e92160c4810d020b0456c8ab30cde4b42160c67305e20b047c4406380c618940d5457b8fee55822b8c3d50eed157612a8ab2834b26842bd899e80c715c40d580630a6e0e040d2850da7a619ea0d2d1d902e24cac06480d103ca069404881f280c7018c2b881ab0a1a14dc9e9855c8af7145c4c9450d84ca425c76d857b0d0216c41d184d30a1a1b4a2b8c0630bfe15c40d5464f95961edc57c45718c9e16042d185708c9f05ec985878b162d17fe0d580f90b62043c08885ff0a6a108c26a8fbb1df203bc11145ff8aba15f4a218a0a8abb4fec1118ca480c706ac07c855d00c516be86683308abb15742d083ff10861f4c492853716f915c632785b68abb3b6c29b845f0cf5156e204898e8a0b26d45a28d151561018e0d580f900c605ec985878b1551139614285050661018e13284e5168a018c4d244e5971610244d744e38ad226c225ac017150d00161df85a326ba0a842db90e900090b0e14282c2895b03bc50844918b02160c58b44678b02160c558445f8b0615f45554411802e28da1c8c09700450cae2c0857d171d0a0e348876a846b19c41de855a83b7131c4d741ab80b6311a0c1c4bb0355053625a83f880b7053463980f9169a168c02d818305c64ecc11a83bf0702150c2c081db17ee344c2608bf90b72553414187f683b70e042c0914b0d5e160483c953303b60a0e35d878e846b160411a8ac683070b8c2d1858103060a0c1df8319046a2ff2141cac7077a1c720c1c5b102e2558c06887170ef1016e07c8c73169a160402d833b1a96550a02dc0f9029a31cc5a685a307020f042c081cd00b613ac9d98283158e239c4e383bf098e16e43fa87f720ee1d6c96682ef17ea0f3c0c18005042d0a0e2c082358dda16da02dc05b17fa271c26382350bfe2b1a11ac3c11db612445fc405b877a0c6402b89de800b016c0028204840f0e041e08215042e063c07481f30e6e024404b83a9246223fa0c3c649050505360a68c4682ab12ec27290c4829b03e45328187002e4c2c5a685a3029a0f64177837b05c608d41c88ae8829b4c2c08a82e30b460cac2c195510b6e1f4448687f707760f5c3ad8205040e0a849ae814d02aa00421c8c58309c616da195d24915b508d64a887f70b0255441e0839105de0dec9668705158d08061bd927a830f061c00b871b145a25fc2e48d4e830f10441e082010676167c11a818712fe287453684c7105255343fa87f70d7641dc3ad93cb28f229840a5832a830f08d4208820106760f040cb818705de0dec23387f70ff21d5c22f92cd132a1ccc55a445f93c61ccc5d94187830e313a11ac411040228b411a89a684030f0410085a308be12b42c089512aa21fdc1c882ef06f64b342b88994895b1e7c4f14411895a0cec9e3855d0b3e10440a585b70fea1fdc83987db218a2d542798b4e895b08042d1845f24920e441ec82ef06f649ec3fa846792a216ec26389e288bf25fc526805714d9061e0cb8186882316042be8c768723315c3828bf484032d544d38409166906d6155820081f3072407c8c4707ba4ec41c083910a2903e60e480f9188e1dcc532801507ba16c438b82e315c2160c1e083ef06f607ec6d487d10a2a16bc22f841108ce0884a368597222206d423d867d0959117e2c193770b4216dc3fb875b0d6e4dec62840f98392311c0e4877314ca0f0407c9071067608d44ca954510521f343fb82ef06f64b344f1423588be1fe439687570ff61cbc3c1874d0fee0cec1e082350d9a0bbc1bd92cd1766131c02a46cd898e01c402a8ba6846b0cec3668ae881f3277411a83c101f2117c3fb875b0ae2160c9ba87d105de0dec9668c028ae31f64574445f898e16ea11ac3c104ca00344ee879f098e16ec3fb87fb0eb641e43e387d926ea08d486d94791a6642445fe80b70296199c35d85350ae2117c5fb47d988122b1a3cfcc031a2a2ba238ec31915c51b362c095430ff21d5c1e0899500e21b6456d86cd06f61c7207cc0f90f3e14523e8d37b17e91f369bd89d68f971784a7147c9817602e460347c595ee015c56441c98b621a440e447c38d7e2bc22ebc5d705211f065f492a317c51efe0c086268f771eec52e8d15144d1eee3dd87bf098e17fa3dfd3c114ad1eee2048a1a8d93284497d8a0a8823165c88884e10d9210449fb83150a1d1ee6588936b18651ede260955a8f6b0f0432f83ee8f5f160c2f247a9950a4c0c52a47a786de4bca3d2d2590e491e86006817a8f3f0f741bd941526d91e6e4d08331132500362cd91ab001a083a3c7d0790eb60efc86d94790e1202dc0a586670f5d1e2e2c1867a8eff4dec60a477d90f235a23bdc4c326d105ae649816b14e91dde2d086910ce6) (ReplayFast.packedGroup 6 0xb0406780f90b3615f402f812509b646ac0a588db084631ca1fac5a10819082e9d88124839716842be820b0b65040e0a588da80bf0b0402f8135020603e40e58c6d19ca0fd4a1c883d20f21b7a1faccdf17ba097636c825c83970b0408180f900be04d4002842b08ce335c3618c3519da0ed4142867707ea072a233c2c10856040c07c86c328720d8441e837320f24af45f4445d87aa336ca7592bc8857040c02f8c6f020603e463986d9175a09761b9881e841747044904103813e2f0c08185610ada069c0d081e504ba082c01142c188560b042d087b8858310ac1608a0a88631c1c506442b858210ac2d08601000a27ac2d0800526d63022215c42b05820b92215c33916260ce4002870715de15f42d085b703524dcc3fc872d062e1b5455e83cb8d860dcc962431786fe0f2a160c42b2762339416085830bca0c5a215c2e101f20b04213d3c30eb615ea160c2e105822b82211c3d514d5104600289ea881b012450843fb898e0fea202c239293d0cde0fa8cbf187e0a140de431785c231b417080f92762057c63988e518dd0b0617093b105810b7e361836906c10b061ff883d20f20b04569833116310b061ff88410f2220f483c80f905824dcc07492bd018a2b62160c719107a41e495e8b1685430ba41b48430846712ec5c14207898e273a0d2d0c32545067659283371659018e031930c82e306743a9405b8ce612ec35585b2800b05c402d82fb046603e400284670809018eaa586ac80b7472c0464005811a05c49d9849105f602341c083c102e24ecc119805b07a605e4031859f0b6e0a843fa818f033a41dc00283170e6e0bbc5af81310582081c655400585f608cc031859f0b6e1fdc83c805b07a64fec04683c102e24ecc27581cd034a4b1c35d80052a662842002c9d51326213400241a587a60a840ce93fb13f2109c427800482e30bec11980f900c6167c0b8832b084616da0b8c1a505f6023416f823300b60f4c20680630b3e14442d885b705421fdc0c787db20f210440a58171085616c417d80630a2210440b88331162d10ae56c84f315a5069604681a505bf507c9e941a585f602341c0823300b60f4c20680630b3e4fec15081a5033a05c418b82df13e5109e1e982a127f606744cc44238fea41cca1c805a88230e043a5440d8b06101617d823300c6179402d43c987a61da21c9c4c116090c5ea3181f285e3036c1084011a8a2004460d42df82e20f24177837d289d0a3634a8e79167508ce046838105190596177948504660592166d0f128010a362d894d6846707fc1c942019786027c2b68103012e08cc07d41b58afa257426d920681ff00047a485131f59023604682fb05ba080a07ac4c71421023604680170c6a03d407f95430fee41e43fa9077036a4f2c14682ef05f6080c1ef8200851b29dc528930314f906d65198a39260628aa07fc01702f610445438a59152e168c48240cd820e1b9c0288a7a816b0a3407f847d019a02d2046c08d05f60b84101408d811a197c17d8203036a028c1ef873a8427456c6bf41b58a6a06d20c9c59b0d0a064a046c08d0e49028e0838124811b0bec10183db0782197c4a580f50902144432f82df26be07e417d820307b6023416a82cf293a0b3410980a2859b45642dd87f529f22caa046c65f0aa210e4240851105be166c0fc82fb04060f6c1e082bb299e0fbc6d491ab03260c5418f842b059a3e047da8f8d011a20ea16fc5b105e206d47e0845d08e211a42398fb51f963eac739861d005a109a134c5eb0cad08a6a6f87f68427355c30c4205845253420dac5b109aa108c7e0413380ea023a083c5110e0d03d617d82030b62197c07a81030c0e09a409985110b62153c206859705f6080c07a82cf020e041432f83e303f60f046d483ef062e12cc18a94690a1d03d607a81330b3e0bec10181b505be1722051c2c91fe6028a0dac0170cbe16c427193de81eb17cc17d820307c603d410e416d8776160c10240f58266144417d82030b6209a407a81b9036606d416f80d502da13343b0416d82da153a0dac65f05f6080c0fd8da9213a0f041bd8a5a81eb0bec10182e101e905b60b680770c0903d60998511259635f413484eb0902197c10982fb04060aec65e87611ce610e42068fab005a10143d6874301ea037c14981b481eb3c0473980531d9e00ac07a460787464f7a2f9c1330a221e922e4c0170c6a33ec2dc87f720f21ea400b8a9289c712ec2e4898489670f0447982fd1af909a609985110e4904ce17d820305c2049419d85b10966102c1348535084604ca134c0e907821e8413484e319f912ce1e087a1067616c4259840b01d2135429a82698c0e16ec3fb90790be609a4364879a8be71eec2f946078b761fdc83c86068be726344c485f32549181e3e08abc862f0f041f181fb062e0fba178c5a1098e55142db87f70eb61fd483986790c0e15f417886b70efd18162069137095610dc23d85d50cf905b62068633226e12ac23d81d7104a19f491c85d50c0a06040b68151023a2052319c28d2461138e26386c91339109e26a847108d210e42398fcb1f5639cc68e91c9084d080e27182028a97503c8eb801c853b18cc4c34203853a018c0d580f90a2216c410192590a95080e36687af04051b363c58a1887cb0f041f2429d80c606ac07c94a3053a138e1bd83d90f690a7614e925900e2))) (q (q (ReplayFast.packedGroup 6 0x267204dc05f000a053404d86cf0b62040c2d181a1269a041a081c40916f1026e0a6809b0122001436781030b46130c2d881710d8653c20b8c4c30afa16cc3fb9079294a0f140028f0d0cae130c2be85b30ff61d345e0864700c6343c9b04103800a1b3c0a684c30136024402f818b0d860f142d887171ca6415c0b884d70092166c2ac810320dd062e2618b610c8e16ba0a6c091000a458c36785b1020f1c5c7ec409b81220534002805f0316109c002805f0316026c2be8aa50d86168c26385b30fee1f6c0a984c70b4616cc3fb87950fea41cc83b819d07b6224c1da8c1b260a420c1fc80eb01da188436b868915f208f41bf927b05ce041c55c409b8afa266c4d689e70776057c04d414d836215f4048805f000a05340de8201098615f42d185b30fea41cc84193050c4241dc60d80ed076a1fdc0fb83d70c72514428881cd0d1215f42d987f70fb6054c1fc86d70c8e067c03187550cda12c2100c5b10a8d06f6261832115dd05362be84c306420534261857d0b42191c2d987f90e5a0e1c1b98a9a829b053455041b18122017c002857d0b42068c2db87f70ff21d6c39681a72786191c1c383731321069e04e8996834726a4213898e8343015c644419d8b464fec9b58adc83172bac4f38b570b464daa0a6cd15135104f62be815f2a06026c28240cf8f8a265a02dccaf00b62f3a04dc5a3045216da048c09b00be00142d8809126160f1417093eb0d021c5c729829b019e168c09e814d163a062a0a6c53d0b621c5c58e8be1179e05345ec413d8b621c5c3408005115e3f42067c5b10e2e06f409e80cf076a19dc458819c83170cc4482882b21322eaa067cb830b42068a048c09b000a16c438b80cf06fe06c41ec8e5307320b841ab88d70122062c0f940cf800a026c2d887170342069c2d186cf27a60b8406785b7084e3f643fa86c120e6180a067c2010a7a033a100cb190ae62c020d3c5a327a6069a0decb610d522d620d0c05f013600145ad845f05c214f40d0867b169d068633d8a9f16422d240af81a082e32e3c2b98b6c813716c40de82e10402168c1e2809b0afe19cc25d89050b661fdc83c87171ca64b0c63b820d02e2315a100c09b00be16841708905034712041198d1116a905562d1857f02a904f609e8b82813706f498580050b621a04100809b191e337467085010d8e1b3c834409ba616001404d81a319be4c545ee41a38b620f14985871705c2394c16f409b8b464c2c9f58c93191a0cc43db882b106232043f187dd013613cca1e814b18fa558c1bf81a2840306f4985805f000a2d645be8b8301e62dfa0dec005022a017c100820b013a2c44589805f000a08040de820a844b0dcc11c86491fda49e4810420b84162e3c98a8b2c8417082c1128b91262a2cba112c6c302be23944a087e10f324cb4599420b95624c5454d4201a7a62d6c2d181a795de16dc3fb9079213e04540d3409f813e43120dec3d709c906d608a809c819f168c0fb864f079e033c3db8b06819f0ba41da92bd0d8e20ac41887a30f2e0a140678ab4834f027457b41538d8613740a993b683431b0c1b9864d0e8e4cb20bbc6c306d21c2a0b9c95d0fee1f6c26d8005036a13c418283070bf1033e1da8239019d05b61848298827b095c5b1413596c208e4599410786e60c2a079c4ed12b9035602f89ae819f0d94a8740bf8d8e4af48a884f6816b192c2d7409f8db22b9a04ec5a30b0616dc33d87f520ee51443fb875b0b060eec0b6952f017e04f4008d07703ee0f5c11580108133017c59e4097800a302202fc0970416017c9d98099012e03942cf85b109a60e8c04e809f26d23b1405d8c28813f027404c8097074616c426980e515a22c2433980bd0d023ba204ec0972a8a025c4e78097013228142cf805b137d026604b805f000a16c408382e5211e15ac0d480f326e6165c1bc831702ee104c04c82b70a1d0266209951b0ca5025e04c809700be027c170809d1956313c3528c14813f026404b805f02e60b8404e8adb159615c457d409da6e60a5c0d4837f01fa03cc1c882408133025c02f853702e601342d0809903ea0b8407c81bd186a0a14637409987a2001404c8ad5161a1ddc5724099813a2f0c579818f06d20ba419f409780be001404f80f9012e02d429b842100be001404b80b5013e03e404c82c12871026612b8c4e812f165c8479373052e06a42b680fd044a03cc13f80230132025ca8840b5800a017c04f80f9026a31cc05a85370b420cdc58d40b580be04d4002809f01f231cc28886e70222098c65b80b503ea4a4441e869f0dc21a448098255173902d637086911c62404c54a855c813f165c04f8bc3040202d42b681a7034203ec0f180d5082612bc027405f819e03e412e805f18da33a41ea8257269632c4415937720e64b6409242c19a5220f2067c25d0582001406785a127d6325419c83cb10c212f466a43cb84ba33a219cc05f1416097602f82c1081a097419c820a85bf0b7c95e882b20e64a44a1c8c4c85bf31ac16f8cae867303e419c83cb097a117463143cb8b4215f42d980490fea1c7c639433989b603e450883b90dca1c8446d425d881a017c19c812507ea10441e584bd19b609745ed43cb8b4215f42d980490ff21cb436c83cb17d110462d0857d000a14742d987f50fee41cc83c92d9070a4a9464d43f588220e8c1fa440da762) (ReplayFast.packedGroup 6 0x306ca289083260a03a40c786870daa533c130808b00ba0bc200cc091012e012400b808d017a131c2dd87f90e5a1d5c3fd872f0f061d34067812520e2006437e80eb84862cca04bc3c501220f6c02480170b3602740e6809723561eac0c49189220e08842b78172812f025c05e8049098e16840c54097817a033c02480f506760f5c0fb8049098e16ec3fa87f70ff641dc839879518365144841930501da03ac0c8868d0d12025c1da822b098e040c1218be282070ed40ad83750dae1b0c11e8310812f16846198097173903d62638018817b03cc0678a10809302f40d881350022045467e8048811b0f1424240498022168405e83c50092166c04685b10e2e040c52e81a1163a292a05ed0710093060c2cc8011017a168409a811501ea16e43fb90790fea41cc0bd8125011a05ac07c8103009105ae0b586b114e1060e09a811502f600443924173859e18da0b8c351007104d606789870023024416e801081f30b74048c1710b4204d40e48091034e03e209ac13502e307240b98a65002205c419d4173839229942888011078607242d887171ca614520aac37506c104d600b907126160b9204cd3b102690246048817102e602640d58a2d0b4205549d68a9e813305540b9809102e202640c1878b1541060e0aa818307aa05cc06a8927107a34c45544183812205cc0b88a3482e705cc0d585a303064eb40488173019e2b820c1c173012205c453241738f160554048850d02e60ffc58988430fa616ec29a839282e712d40b94155819e0242079c5810b420c6a048c0f30122060c2638155024a03540cf85bb0ff61cbc19a85351691067e2b4818281e7060c0aa84c70b761fd483980d50fdd02460c184c702aa03cc19d80110b4202440d58b4f145a15f404b862a81e7060c0aa832b0bda06ac5aa80f3169d060e0aa85a1134e4bb442187d303b616ea0aac3d7030605540da833b033e1604639419f898e17bc0cf809b17f506d66a881548307510c0aac9dd02aa0cec172415582aa168c9768691108650943e9819712ba0f24aa28987002235245054155836a510c0c1817b02aa353c633415582f6055409241b582f628340da81831a9d06d60da80170c4a26120dac1b52a8a4ecca6441b587a605ec3b48a0c833f140c0cf417b82f6099400841b18022001453941038b022182024c3c505f606840088a5d149608e40248f790cae0d1408140cfa616033a0d3d3ad15c1017e02f8230834708e472e41a1a34649f4108419f895a278a0cec0690385064e788827b1e15062e5c28097165505de1cc952c82e705c451140cf82e205ec00b8a8f02e2005c542815505c205c400b80cf02e605ec3b880bd05f2298c2078a6c82e7026407c8a2e82e30b8c00841658db2124a05fc587017d05761be816482a70f04316414f8b0e13ca02fd49100bd053692c8192827b0f341614135878a1e82091c5a526ad041e04982a881eb138c06040cf99f60302006c3c5001902f631a80c0816b06ac625409d839a023204cc2fb0405005e0e68016812f15f417f405f8752114a016c4691b0d0046008802d012e017c61085351869017e04b805f013a160caa187f520e6431459e4011813a001404b85830132302426085a30b721fdc3ad9541029e057416587fb0e5e1f1c3fa9077076e07d432383d7200a329460d80110456188436b8689022e094422a90dd099d00462f480108133025c04c409d812e00b49d98ad08137168c02b4097805a150c05a809d0136025c2d1936b13f9027604d80970b461dec04e40b5812e06d404dc02d27662c1455e802d000a16c404d85fd049249e41258f45000e175429b84350e2e0afa04dc005005a4ecc04d86570091026e57b8ab715d6130405a4097805a150c02f85b10cae1c5c9e285a116661edc59340498c920122031c0752239012611c93451fed00b60168c330136018c2d1802d012e02f436185a3098e249402487f90e5a148c5d240bd93aa081c024409b805a15f433d82e117f5025e016809680c70264016c005005a053402f8063170a168c05e8057078a3c345f6805b013502f602b8c9e81370a047c04091898e168497686911082210c39787d30d5d018e02f802d170a05342d1936b1621016e64f823917d900b608385a30a2e026c29e8005019e041c0318091024a326c04d80f50d0225743fa90772796168c1e2857d000a3c34016837f00b500b64ae87fb0e9a1fdc3ed857d039a05cc01680bd1fc601ee1b98be0805b131c21c8127024601ec016805301d6040c470815309cd03d626383c50b3641bc0a581ca80c7026c29e8091000a458c4f886cf020e168c067809b024a05dc4fc837f01ea1a044e68a09204a12ec986806320a6072c3fa86f108e6052c3f19429214903d609283c50b3641bc0a580f50395041e02f8091020e001435f857d066220c43cb88330f12026c5ad81350a7a04942cf83fa826b19c499889a2820f001436780cf00be2d843618b61078a3c34599813507e6089206ac6911699033e04881070b46035406784270122041c2d180d5019e0ed418c81070b46035404880cf000a1b3c2be95350d860dfc1128ac4819f00149b580ce820f024402f80050346041c1da813d0ab62ac2083cb6127822a82081c2391ef23e041f6861e81ab024406a81070b46040c4924107800a069a06ac09101a9040e3fb875b2786)) (q (ReplayFast.packedGroup 6 0x51400783b30ace46aa0d8c3dd078a15842b786372355037606e9185022a134c16e8111000a3eea017c3bf068219a4a10882b005e41dc1158215043e085a076c0ed02f60d040b941ab88de010420e4005800a53fa0d3c0050e71030600280c082c300140b041a3800a0af20d0c00516a5067e0028c2e83230014264418b800a33620c1c00516ed05ee0028aae82e700145c0416d800a2d0a0b5c005186d058e0028ba2826b00145984129800a2f32090c00517e504160028ac28207001458a40f9800a339a07ac00518e103ce0028a9081db00145c940eb800a334a067c005140101de03b806908f103162e584788187041408e40bd8a7e107a05ac11d215d00ee05581290075028e05984fc813b16549dd409b800a030a04cc09916ba1afc5b040998d8219aa04bc4a124bd02460028be681170014665407180e22fb43608bbc80e31afc3618bc080b700145c4401780b6005c1ed934126a61c5a02dc08b00b607ac9d99277252602dc0a5807120e202445b08b3716ba0ff435f838f298d0246949814b2766026464d407b93e226a436e89ec80e3022c949814b276607ac02d807b00e202445ad809701330f5c1fe8c94812f22bc6498649097e431486586ac81232c8c5cb8bc10b122ee2038c07107ae26a203dc2dd002d01c64f889e90a62272202dd3b3002e022c949814b03d6016c03883b90d822394048836925aa01ec2a9943b165902465e4931505ba305a03dc2e906d21e4c5ef407180e22e3c5998b6d0b4a1b0c32483730ded01c6862883f0f3a1cb45ef8bcf197619241b9838680b74ecc3679293029607ac16e837f00b601c436088e5167e08945964071971e2ccc03d8b4480b707dc9498163029649dc9d982dd06fe016c1dc86c111ca43141eb883d0f2a41e489f8071090e5214173830f072a0c3414a8373173d016e05b90c5107a439c3ca809118762fb41da805b06e605b2048d0c5107e1cb441e87db07ae1b642d386c310720b6c37a931f04d60dcc21e854517b1022e002808b0a221c5203dc6c30715005e00b807b26a6311c03d9353002e07ac9d992930296024404b929302964ecc0f5935307aa4b641fe884116ba1e440778389018a1dd46464097935227b41e983fc8123005c03d93531935021e8a8814e80f7001400b807b016a021c4f0407b802e01ec1ee9455000a1cac4f7408d800a326203dc00507aa022c9d9807b14262e3465c92d901de086203dc00501161cac002807a81170f1448c4087800a289203dc9b31a5627da038c6710cde30aa024c0051969005e00b81eb0091015e0028cee8093012402ac0050e55012600b803783d600660028a0e802f005c00c8049006e4ecc9498055169d00de0248019006e005c949814b27660f5c4728bfd25b2430c6b14037802e41c49d983b900ae00dc632404980320124038929302964ecc00b85a525da239441e831d167d01c683880172526052c9d983b90b4a0f548d383fd16f90126a218048806f1b042c5803680af4a4c02ac14b11c9012600b8049134e4ecc4d885a5089e4bb2024c019002e01249d9929313be052c36e40498032005c93b9293016e052c9d985a7009241c41dc88e5067a2742024c3b911ca469c5034019800a005c39580050d824ecc50992bd10621cb429189c2802f4ecc024801718ee2d5436183630a8a318200bc3d5002e166c8d5814b21be02dc83893b30b4a00645c780551689006600b90df016e41c49d981f70032005c83890c510821e4407780c5187100662d282fb13aa09d41da883d22c60062024c017000a166c8d5814b20e24ecc0248c7518021b0c1c58bb0809300141ea859b2356052c86f80b720e24ecc2d28049171a2d0c02ad2ed0d8629ac1da883d06c2155c11f8844809307dc024800501de0f5486288410f2253fc8cd8c36809300142d28a1313a64bb41da86c3107a0066422823f06c1005e9d980172526052c00c8c7716aa15546354019802e4a4c0a593b319d20f54361883906c2161403d4017800a4ecc2d28ce3142e2e4c63d8cf30b0a1a4425f81f707ae03bc26d908304be435441e88410e461d343c8848302420b1c13b8bf28023101c40d881d20e61e541c68710800b004407c80048023024417080170022012407c85a10b06006404882bb26d616dc52787fb0ff2131c3a687830e5e1d5c3968055172d012600c89ea802f005c577801980320b8404840198b42004400c85830b6e1fdc3ad937f130e16849b580f914a9006600c8049098e16ec3fc872d0eae1fec39787830e9a005c04882bb00aa2af2024c011002e288a00cc99d002f033c02b808b010e025c02b80190092027400b809100e2023426390df016e0b4c5da409780ae0064024809d002e024404c808d024a01c44f2408b81320492043c049013a015c04883e3010e005c2cd81cd078a46ac26390df0f5602dc8c4869d0439015e04585810032012404e808700ae1ae419d809b1811015e024809d0032022c04385a1002e015c8388b3681170064024809d1935021e00c8049013a27aa02ecb2700fa068a00cc0f3003202f426385bb0fea41cc024805d0132021c97a8b64810f131c2dd87f90e5a1d5c3fd872f0f061d343fa907701220aec6968055178d017606780a28033024404b8049002e023405e84c70b761fec3fa83c50032021c02e80eb1689017683990770b36) (ReplayFast.packedGroup 6 0x7e0458225003e03ac106818d04ee4c0ca8289e725ae30120c6c82b001a2dc4839820d003e0894862908504ea063434092d705ba2762106c0eb001a08942ca9097018208345b7827720f206ea106c0eb24b209f42ca90970182007c0068225041a4b5c4d689ff257606ea106c0eb24b209f42ca90970182007c93b80b7001a0894106883320f21e240dd89ad16720ef49839308837749240dd8ca6841b4c0c38186bf184503ae00f800d04fe49dc11280cb03f2280c5bc8cc525ae1a0461380eb031a06f49248ca705c20bf41bd81530b962f641198661041a1cfa0c6c6cf0e023f3200fd277016e00341128115031a33041408b7904ce0a543678701003e3f3214ac225001a49dc05b818d19820a0408a8595212e0304149cbd90cae08cc148c0a500fa39a2140c115001a162c14093030e06541435f829105ba308a148d25904ce2d5a140c4bf10661cbc9688bd284ef09dc13e9259261e320213bc70321b21afc6409259198506360c68b6f288631620c6c115097e06346308b490b16099c62e86bf0e0620cc39792d11751089611292d7001a09dc33789fb16de510c16e8c5884ef00345018b79288609da13fc28124ee0a4416e827e852350ac6308c590cde0b941598fd085034b5c13fc6811fa20896112866f0ce2307a13ec5870b16330a13bc2dd18c1099e13b80eb0902150406085332946283413382dd2886317a13bc0cf03b3510c0a240eb81d620f413b40eb89021d6c9c08b0520f24c0c149827d01d616640fc83d724b232241e2927725264ecc9f8814b018202bc1ba81d919a216ac270849c84fb03ac873811524b232241da827d24ee02dc2028bd884fb31841708a0284ef0f5c96c808b04eb14cc664426b814a12e2133d4a3184909964cb85d115d9098e3e4939c843f087c56640f781ee0b3c9e68d7c84c3495ca9b425f8a760976964847484af0bbc1ec948e84ab0f0439a423b84761b1433a827c842b163c11a821484a31a4c7ca424987c24f3411081b30b19090e36c83f082bf2c8c0af8a9a8483065c0cc8b64847f1b0c58c423d8bb255b211cc7cb23ad08ce32393428463191c3248bb6845308a4aa98be0845319c43378b9a843f0a4c10f89cb01722c0a112ccc50ce6309a10fc5d1139508764ff8b071986539466742199d9645dc8d240f5822a03d210bc71707c900be1df8207005d08563489085284a4ab4180883c805f16a40174211a10a2a9a107cf6b1d5a073c7a040538c46014c7688443032108367db86a11f85082e23292328413141c3a741db83b634e442e886c840f16a48d34203878e091c3df42018dce07ae0b28000817b02f4887416182c20d220f2c69118c5076e69c81db089210ec74e41db9d2a110c81441cb856217720e4c5650b9d07062ea94b6837b4d4c00a80c083170dd40c5410399ee0bf207ac00d01ea06e408180571af202420dcc2e302d506d61708110834f04b4045412f999a2c1466494ed190504b6096812f03621a440d341b18c8e435a0d3d28d025e044432b8fc4825f14e4171853f2892063c006812d025e0db46768c35162635e45f2412f97c630cc6748d79162104b609781b10a7e4ed40d3928d07da04b432b8a6518b62eb43238377074104be0d88591276a16b409785cc836306d40d8800d034e4a345328ae103724a8c35f8c6f10624ddc39687a7189d06e6006928d15c206d4a24818f251a197463941b5a51a31b20d8d28d18e5069e94681a728924ec4006818f18de31cc32e8ae0834f4a342a08c6c83474a3462d402f83ea19bc017418b8b4a1b6437c416f85ba05bc0b88c390d8230220b8c6491f3653a47ca416f86e630220b4c6c10d7e302a0a2c05501eb051407a40f783f60b3ca2580f6828b0b8400c411d8b8644748d44063a9de018c2e140fd86e23c7473094d929cd00e601c812481f71754a5f40e98ce219bc5fc40d19eca406c0e88f3c811b023478c8f5d03aa395a046c08d1e6a073c746408d83a6074472540378bb62cec3388b82801f0eb40498326801b003c0f5800d02d2026a006c037001e00340f5808d033e1a0408a84d3230a3ee2046c08d03d60b7407a408d801e102c074800d03d6062c1c48056801f07ac0078125002e03cc1ee80fb001e049400b80d101fa4b2c9f2859d031e07ac046804881fb07ac0078125002e03cc0688049001e04940cc83dd044216740f5808d8dc20d9c948883f21c2429407c9259011903ee068800f024a005c0f583c5299a03ec07e80f300920244370836b00fa1b9c74740fd801e00da07dc00f03d60fb406ec1a3003103460f580dd20e205ac068910707ba088407d81eb000a1674074810101e903ee068910707ba08842b0880b01560c9402180f7059e051206ec0d1001e07ac1ee8221078a441c2b093ef1016037400c40d1878a0f74007812503f20344a4b856f0ac2202c8d58043023a02b40b883b281af3e5c73581d51e4903460dc81c1001e049400b84a4801f035c00780fd220d003e00780c901a20b8c98581eb01f603f4a4b8561235604fc0e3807505c20444002819f0d02403c0d3804881fb04ac007c3dd078a08241078561292e088407e800f02de35f206bc1eb078a0a5c06b8209041e1584a4b80fd0276026a06bc29705c20f7406881e501ae032408e814505ea0a442f385df0dc6099a0a2c3dd078a07e40d894970442)))) (q (q (q (ReplayFast.packedGroup 6 0x21d43978539010903c6254876b0b1619245d540d585c60b845fd812d05c219c40788b21153e192484f88330e5e035435340f185c203c42c78ae081e30b845d682e304ea19c4384882b20e60b8498a92e515c2313c1228c4681db419482c86a320d902465958b3d01aa2d3414283d50d4e203440790730f1a439c3878d65058a082436a8b6504a6178c5ad40878a4a548c24640639efa44e468490ee80b73de40018e5d02363bd202bc159029d012603191a880630eec99d4005842e0014171814501ea00c410e80ed02e605ec0b685ff106500c6171816b00b60b8c002819f00ae02440a282850b0e0ef438488330f12205c6ad803103ee0f4c41587a30f1a08ac11d93110d161a3c024813d05d60bb40784005800a015a00ac0872549001602d82e301ea00540a280050ce205b456881a5210900160dc814507aa00541718275028a016c2c38709105641cc15d80f501f2001498840f9a10a04d204dc5e727ad005600a809a810b06340d886ac80b703e40a2809b0782016c48c82bb0136016c1c081790a86195c17183c124b203d40d08b5f020a1c5c042410582c60484094810504ee0f3411b943103b102161c08779010a00fc164405b842e016a13bc163024222040824217842e026a02dc05b028909d61df83bd15a1016e07a805b012203cc145804884d714cc038409583fe07f404a419188720642133c4390849007e225801e8103020400f4265898a007a131c449003d097e223801e84bb111400f42598886007a12bc441003d08e621f801e846710f400f42318876007a112c44d003d087e326801e80bf0eac02f421d801a016a106c37b04ad08261da867e80a7110c0294203850e0e6a0a6c46b0299076e0f18208801f0e7c00741ab8c1206aa096c12d01e907661df882d213d070e7348fb702363bea0a6c0c10a82448a06ccb2b01de2eb203fc07f003d033693b80c101b2033429c801f029a13144c3414d819a030429c801f0a6641c452a8a93151a191c3388587072d03360a683330199053693b80c101b24a4c05b8a791526003451a83d70b5203048388a5502960ef4338878714ca291498a8a7302fe05341bd8a8d17ae0ff40df812483770ff40a786bf0b0e0e143ee92d28367098c13241a780d2205485c81c2834718f4318805c831b12dc00f4187803e17ec7d5416182ae0564605412f8db22832067c6cf051201c479b408ba59635f406f40838106007a02ec47903b6007a026c403003d00461ba86d90b4a004200fc08b025e14cc045812f0b22033c9da94490b5a0f74026805d003e2c140c3818d28f2052c0b081a30782032c0d380f72811069e1ee81fb09f61df20d1c1a302c2017453789e70cae2edc11882908347007c582804d031a51e402e81570d8242b4418872d0a4629020c6c05d019e069c50182931505061e067805d0182061c5ec82330cae069c1488a02830f013400f8b0521b6058410f8125030e27ec16e8341295e27620c3c04d003e2c1402e80c11bca2f4432b826a82c3069c06740518a5a0142097c08b03b2033e067804d003e2c14097848b199904be6418161025e007c5828ccd030e09146534187803e2c1466683bf00ba4924972931915010586097818702c102b604980450556037c0ff80ad05f9061e00f8b05048a022c02e8a83294614cc668416182c20972097cb79003e2c140978b4905c226b49e090c8825f04bc4d68187194e1224593418796f2007c582805d146201342458b57078251e40a582ef06f609549668b27046e1e041bb807d030d04be00f8b0516f20b8c5938d7916710136026812f16e2033c0c6875920ee1d6c04588cf0a6606ec643412f809a033c0c6875b003e2c1409792fb16e606ec642412f809a033c0c6875b191206ec5bc404d811616b4026812f0b9a1644106412f811604bc299820c825f022c3ac9073025e50e40d187590fc6022c0979449031e048c00f81b30b22164c10e41b381161d640c6812f0db251240c787e30b4a146426c825d00020d341a8823d20e650e40d980cb009a16b41ee946d276a07ec3b18837003e15e410680b30046080ca04847b08260b7433e84ab03de4fcc4a782550471080e2d683dd28da51240d993b50166008c0fd820308fe0fac1474203803e2c146218c61040603a4699404d8116172c04581a70eb206340679449031e1d8c41b875d0eae1f8c839801f160a0834299825d024a013428d83e50db2169464489e700021464399835509be424469987ef28723e3435e865b0c460962106c08b03b3512402e854d26ee14b40288ca6831b1d8c41b801f160a42b466641618a66022a067ca7f00bb01740678160825f069c09240cf8e2e017612f808b06fe007c58292b70a76017408a82e1019e317c49d8b75042a3342067d2b10db24b64000883d047a19642858ccd20f2007c582909110e2514c7cc405d8a764adc00f8b05024a1b64000823d0cb2333402e89ad27822ce4593864905ba2d24285948280bb007c582824507ae04ba00fc01f2616033c02e8183802e14ec092405d94fe333402e801f20e230841de8183198e03ac5e94183819e007c29994a30da50176006818316e6003492c8b57003e41c459c930b135a029456b805c8307033c006801f20e22ce498589ad2526052ca5288310eae528459340cf801a007c98580cf03b2060a075c3772509) (ReplayFast.packedGroup 6 0x198c3a2418b839a052c1bd86cf00e246240b881971e9d05c65918b3307721b0400840b38d8205c2042c08504cd02ae05980ab21e504de72991e702cd04b610f8070820314a402e40dda37a07ca00cca05077e4c8c418872d105641cc00c802f135d006600c9449031e0374506929113e602540d489eb0316030206ec01927624ddc06089f30db60dbc080402f87ae00ba056c0050e2e037204ac3c100320dec1778095015a14e40d740d785de0dec1e08fe904a902b600c80950a7202541f28657015a04dc2958529003902b600c83e50cae0b740d28d2702590256177837b078202540d781b8812b02b443c837b078200641f282ef07b202542a2853f0182503c9ec93e11b9a0bdc00e80d728220b744e6409586f60f04313800f05de00fca2786290b6a4f340fe8095033a3c6c3b241b980320f940a980e1034904de09b8018815b00641f282ef06f60f04056865701c206bc0dc81378d02273409b41b981c2006432b80cb05de0f641bd83c1036206e41d98107280a172c284805d03da15320dcce051bee08e41188d17094e383a0d7d10f2a6d04de2e581b881c320bc09640ad80320f942e3801907ca04dc0a982dd078205fc1bd83d905de02b40708111044606bc70f8649137d06be1f282ef07b20dec1e083b3020e06bca0285c10af21ad427f925a826f0f040bf837b07b20bbc00c83e5015a038434089cd1b2e0ecc09b9401047a072a09bc2ef07820f641d9837b026e175411e801d06b248aca08413785de0f041ec83b306f604dc0e5d22b05c904de29f90f081c3049400c83b10dfe0ebc049832901c21a044e686d91f9e08f429f86ca81c30ae430681ca815b0bbc1ec837b078203840729509296a02b401187cf05ba460412a8329015e0bf40a9820d283a1ef42b3856f0196077c0628d270bc614bc11e813682ff076400c929302fe00344d78a05141616a41eb8a110b0a1afc389883d20f24b020ecc22300324d4c06092930b2a07e410183db137e0b741bb8681139a3e5c6cc8314837b164c90941b9837206f48208231209506f612f8233207506e681a902b04ae40c20dace6704723eb20d2c5cb0251068687a8302821b05140868e6304be39a2086c2250219067e72482571c890136026902e821b3e94131810c82db195c0b6417b87be20bc99a919082f31b6496c92990de905ce11f8af682db082c094416b8dce00041818164817b16b402e94bb017a509a0b1c25d1ccd053e0d88fca828b0434733413d82b2056c55041359632055c098cc9f02b22bda05ec0bd082e494c3098e40825b1d948ff85e2825304a40968fa504623eba096c25f04ae3e82094cfad1f4608cc7db41018a7206c437d40f381e604a4a248a3502022954095c12b000a261a095d44305ba2992080c0f302522a3c08080cd14462a4c84f858f106a1cc49ad82e1130d0406a248a350b4e29940ee81012892001414e412981e62a3c0028987025604b452a8129105641cc16e943914c904a654983c3019a288c2c785ad276a43649518a73151a14fc16e80cb02523944124412d95260334511909f019a288c05c8a93105620cc8398789102e0e3c96c412b800a261c0668a23031e084c51a812b14aa02e40668a2328a21d9c3ad90db152504ae16e811103ba0a7477e4129838a4b2c1ee812d0b5a4f92067c0a7019d005e00b812481c702bc071410d9f6e007c7d14105820a0432090cef704ba3bea086ce631cd208cc732409186be0242082c1051f4a08e47d7410584ba007c7d040f59d86097476340e3892e11fa064c10f021a01bca244091905e0d72042c7d5032100c6003841c800b032407a8085006235e406480310c92038c07a8671012204b40428005024204140948283154d04a60648091006203d4071931524b2322a090d4a50d7e161c415829f20e602dc93b8210820b0a0c5c240e3819203d40428031077a4c8c419872f0ce21e24983869101c503d604882e3185200c432482e3019204b4042866f05062cf2018c2e3012208a4064812d010a001407a8105077a0a1498380b724ee048454d8031165104861de8235040e163c55d41058f0a1e2483988332606421459440f585c62e72048c0c9025a021417181152616024407a8ad1163e232c10a40f581220b8c064930b04ea001409680850ce20f54348822f0d4e06c429c8abd213e163c415823520e650e45974091819203d433882e3025a021417086490506024207ac2e301924c2c0968085022a2b4459e88f90429032604280c9031e03d4348942481f308f416640f5825a2e2a064cbe9025a2e2c1718c3901f2021484288410f2220f41ea80c903ea03d41f683e7050a1d041dd82c5072a094c1738357196d0326064930b162d03265f4812d010a0b8c0648ad115621b4458740c9810a0f54171868101f203d400283ed07ce0fac09682e11eae03240958131020a00dc84288410f22170c12982c50dd630c2082ce8504f24a2c3208657229a0ccc141854501e2473a07cc0850d2206d47ea40f58d220212078cf991cda074c7a640e986ee195c10f80831d1503260648005252607e417082e305363ddc2eb832281ab3aa48268259208500560ac8014810b0b84639812d000a0b8417180d5010a2c8459a9315077a2d1c92c81bd01d62e12042c00501aa0b84171930b01d20f5c5fd83bd01e2079498185311066)) (q (ReplayFast.packedGroup 6 0x1c290852b03da032c0d4800504724834107800b0832422c05680c707da01d48578e3c80eb001411c920d041e495c101808f03b60cb2005c0070a5606e40d480050472483410791b107da012c92b8401001601d4047c6cf22c606c406a40758d9e003403a91a9045e0a2410c8a3c80eb067c03f808107ee291c05f8a3c801707ec025925729760cb434c841501f1001e11c820f24ae001c03a8577011e48d484586130a9a002c0f486cf0d3203e61ee83c105e5023e107854d035208e4906820f24ae07a40f1832d02721064974841d01f21754099808e8273083c11c925703c607a4196920d001608d40478e75263a02f616a8216811f1b9c0b2400784724834107818308ae106420b817d000e35f400585d90baa07a405e86e9011e17c40b24075835208e410780751afa1c3203ac239019607a4100920d041e495c09c8e7500ea023c2f085d5028e10742bc81a3001506a60028239241a083c92b81a9008e497c24f8499083a17642ea81472a4a032c12982570946068c9f481c503d2078c1968165026704cc73a416580e205941104257841e1074906925703f60eac1ce9327038a1a0c03a81e91cea01c46ce4253841e107492b81b90a4e0eac1ce9197264e0cbc03a838309de08bc6ce4239800a44c4ab8805c841f00140ec81dd039608e41078001025e01fc04086d91491083e10781d90396001405281dd0caa1ff408242459b7e39ca107c1cb0362083c0e586571b7e020c1328fb6810708e400281cb03b226fc0418986847300140e5865703b2029473481cb0361083e11c81dd000a141c0ec81cb041d08fe733823b9cd2095c732420f8cae03cc05281b1041e195c0528e8103fd08e60e581e50c7608e427c86570362364a11cc005039613420ffc23b03fe08e412c8eac8477414481f825d1d4908e612b81fe846f194c0c1818c82873c840ea8f92805b18ec0c481e524a6012c28384a1092a00b40da85d9046e050c0dc84e8846f012c0a188272a2900c68818031085d08d60dc81d9040e440c018c5d50061004e881842f002650620cfc19f1c8d047e08f8e9f044a40f2118c25d04ae391a110d049023e41820ffd047044a3a820d4c1a90306497a0e7cdbf028b0514823902d003e3a820a2c1450466097474c41b58c7615e20a2cead047240e20a0c6ef0001039600280e52ae236fc07280b7028202947d68e6704ba195c7db414183b2079c30781451f4646cc0da40e5800a02dc0728dbf1e9205042fb814d8cae04a20a0cfad036a399c7d1825d24a63edc79081cf0299039600287fd1b7e0394092841b2466552436c814081cb02dc6df81dd0c1e039403686570289039632190fe80e707ec883822100e624bc1f1920b0a3d037e2c38702815f037c07280af045102b60c181ff216902ae05580ac837b06f405640bd817a02b2031c063015908be13580ac81930324056414d829a02b2066c0cd015908ae87780ac845344e405641c9839202b204ec09d0159087624780ac8437086c05641ef83de02b210bcbd50159008601080ac842b0b640564213a52602b2108d449015908269da80ac840f48b40564203a4ee02b20fed2b7015907e68cf80ac83ef468405641f5a1e602b20f6c5ab015907ae2e080ac83cb16fc05641dd8a6602b20ecc5410159072e29f80ac837314ec05641af8a7202b20d4c5910159069e2a280ac834716b40564199899602b20c6c5cd0159062e2e380ac8313171405641838b2602b202cc059010b188c04241418282060c751825f1d55060e00f8263209d050681b8e97044a40ca08fc25704ba3a8a07cd585095503be96f80ac81af3d8481b85132051031636c87291ebd02de132818d1409016e6838d0b1a31010e02181830316045405280558cae06c4734404380aa14e405b805524ee03e41558183019a4a4c0a580430316045400681f9024a14fc062805b0d9e06242a480990282396469082af07b2066202dc0d700aa060c07c9277055614fc0628115024a0334949814b0086062c00683e503321b9c0ec8f1b293a11dc23981b900b5035e02a818301f249dc155853f018a02dc1529071019a4a4c0a580430b2a04541e2800d03f20f9c1f685cb0b8203bc06b81a481df045409281990dce072a06bc34b01ae1d942288f1b03450316838929324ee010c0068433027e069c0e291890ea2054c06b80c507c902de02a818324ee03e415582dd016e4a4c0c583c5001a047c92c8539022a0494077851506960bbc1bd8197847a52e208fc0550306033493b9293031614e40218115024a065c0ee811503d503e602a8183019a49dc949818b022a06bc09281a9023e065c07c81e503d714fc2a441e580860776727853f231103e61e2800d24b20d2c177837b01f1017e869805e823f07e400683c5022a062c02a9277252616540c181af035214fc08f837b07da1b3c2a480991d69047e1ec8a5b0b8206941a582ef01f103be077811f279d076636c8e5a839713d45b241998332065c5b681bb16cd06e67a386e71e9609c40f541a9835206be29c80548307060c02a418b80aa062c0668183822a060a0c5c07f0a72062c0d4c6e7022a00e20c5c07f00fa073493b92930086165408a83c5001a07e41ec853f0a7204940c583ef0b820694177834b047a43c47bb8328834b010c0c4861b2312050c0a0835729220d4c2bc9105055e) (ReplayFast.packedGroup 6 0x31408c81311d7501de079800529b20674a5980430246084c2a487650dce04bc39480c51eb2047c1368f5480db00c4044406580260014a6c80a500a6060c107847708da06bc02d82dd07b600bc1f6856d0ade068c0fa819d101252cc03580430426152418a876505a21b9c09780ec80b715dc089822880a700140cc80a4808b0014052402d9cb63d8c08d8052804700b4231802d08ca008c01681af034100fe02d888d1ada09bc6e74023804611640164023805a01b401f80770baa10a421680230332019401894c28047174c0cc81f90452158c022888f08fa093c126801300460c4c1538149068e031a03bc02d033201b401f806500f218440fc81af086e0ad4018918b063e0014077952280cb060c032406d8332060c317845b0c1601e4032c47b0b7a342411540638db23a3a01fc02d08b206bc0cc803100c611ec8c58005002603cc87a8125298607e47bb80450baa08f405784370bc600340218077025e1ca408f4031855a0aac0fc402d8cae1dbc018802d28b2195c1f6821f1f9500b6036803f005900c600286570082004c0f6876f030600c4277802f0ede36fc0324041802602fa018c1b9014900be1f6818c805b0014050402b805a004c060802f177200ac1bb864905ba0944622402f802603040ab802f29ba2f82017c0130182045403e802b01f900b655d801301822bb41b8802b01662c3a015c3ed278a01f41f680351ce5007e7398fcb04ba3ed200dc005005d005e25f80bb0e9251da009c1b9034e00b4009816d0101004e0168031034e004c1a28187003600c400981e7002e069c0dc882f08c224bc04882730a29004e0f28189005a00c400d8005034e07640dc8159020a20bc497801f2ae21ff4103801306ba177c0da843101c600aa016c1a70cae07640d3801b0062034c06c86cf008200b410883dd2ae208540a0810a805b07640d3808f003600c406980d90d9e0014020809724ae005c06e839d005a07ccab8810f014503760ec81a7011e006c01880d301b21b3c0028041012e495c00b81b907de394c1d2802d03e60424ab880a281b30f0413040a39ce6042ca8c80f50242045c8b1404183b2069c018801b000a005c0dc81e7229e010409b918d026a3f52047c1d90036001404781ab2376028ca2b408f811e069c11a801b01b9023e0d3823501fd00c60d381d9037236fc06c8031011e03fe0f3865701a9023e0dc81d9034e36fc06c8031000a049407f914f047a023a07fc1b903b2069c00d8dbf01b200c406ec0dd01a903666df81a70372020410581a71b7e0532047c0a301fd020632b810c80370e040ec8017000a069c1bf81e9042206e40a186cf0cae044409a80d9011d005e0dc801b05c2005a00dc15907b6069c0ec81b9000a006c6df93410d9e04cc1bf80d302f652140409399025904ce00d8dbf03b20f6c9a086cf05ba00140ac81a7026607c47f2812d9fb2458c09c8071025a05bc05c8ec6826707640d381b90102081c87a85d5049605aa040c6cf1b7e0204085cfc71f6209747394081a2c601c40408e728037006c00280a3834e0994051401b821605640d381d90372006c099854b0d9d04ce08581a7019605640ec81330782057443c4159834e195a099cfbd025a3eda085c1b90dce001409281a70cae006c07f820b021503660878efd1f8a192406c40d3873251f2051c0a30372283400b81331339028e00281b9141a005c069404b809607ec10480a30435050e0dc8d8c8163001405882cf019104ee2ec94da827305cc36087c281a7034c4ce41358dce000436c887481a7069c50885111b7e076432b801b1416084406989ae8267001428886d9026627ac1f293410dce0f6c088822320d904ce09986d90a2204d40fe89af0f66284209ac9f30dce0da4813413387020dfc4f589f305420764505413184823b5a091c0050249023e097808e823f3d7c7b486f31ede18547bb40db8b16161450a40d581b60352085c1a7037208d4aa4810c81f30064508402f821603e408f84bf142226bc017899c823f042c07c80b7097e28444d7858b023e06bc092410b801a042c07c411f82fe1a6c4f540f9816e336c07c800d04220f740e58b09031e33541df92a525f620ac06087e326de048c09240f9835e2dec66d8125140a51eca5190c50232030441e80f90eb6436c584410b897e284400c899c81f306e400b40db847609641128fae81ab3eb40b18fb6803f364c6c28233003e362c1058d00818f0f740e2409d82620bec0ad8134811f088c8b1906a80eb07340e28729025e088c7b640478cae11ac32b8199008e195c0cc82b3046d011e0e481f4800f001c11c920d003614ac11f40078472483400d852b041e001c0df81b7011e011c0dc800524ae01d4040821304aa17d2047d25303b60e9c025813b01b603e203ac005041e052c03a807f138205640ad8991013a26e203ac01b03722912023c19f011e3cec12c8f3c80370014063818b03d6001c05f81ad03d207f4065820f047255c4906925701aa042c03a80470932107499385d9003501d609281fd002e38f4a908e7506aa01d2085cd4d22fe042c07cd2e9037903560028125041e08e4ab8920d082e08f403ac6d900e9031e11c9571241a07fa05fc20f0a9902b60a18e66811f067c11882251e7101d608f904f1d560964822400b942a05644d0400784724834003852b03fe))) (q (q (ReplayFast.packedGroup 6 0x2005c245010100060418005003e005400980c1140a036c000866f003200444cf86bf0e0620c439687a7004e02542fa81bb001500460028015140a000433780db003e004c060800d042605fc0a591630e0620c439681af141a101c03d4001800a007c00a801301822854000800d136a157c005c1af1419000600289a1002a004c060800b003e06bc0008a0d012a458c64d83b70021007e002801f141a00540178023012a0192011c005002a004c0608a05007200642c58023132d00e6002801501f22682017c0050362007c506801500260304006817f005e326c4da8375013d00be0028015003e00340bf8a0d00260304502858b0046528c4d4401f83ba00540d8803301ca36fc32b8005002a02dc502904b0cde273450a804d002a087489186170071002e002800a802b000402c80510332060c017800500a2072c01f802d141a015c324801f20e226444e280151381007e00289cf000a27144e083bd003d015e02c800500a206640c1818d039600fc0168a0d0db20fac02b806b00da01cc09d8003137d01ce02c86cf07b2004c01c8e2304260694101406d80b200141728183031a0fac1778153038201b48df91d7272a48ac71382fc80db418411e940080d7001417283d90d76458c43c82ef2802529c194823d272a48ac191405787d6004c83882dd00d600e417780570d7621e4194938b0b69015e00286d902f21bd41ea881d13c6277c4ca87db00ad01ae002813b02a6000c8b189b902aa26da028c041007f06bc0d8806b00be00c46df803f00a101ae02c81af030600c46df802f000a004c05280e9137d014600281dd035e004c32b80a500720f04177837b003a09840804039800a004c2fa8038807f36fc0d78657000d00e6002801322c61b3c0538f3e806306bc01940018002019400981af036200e4002865700623d2a01cc051000a27ca000c00500260844006843103ba00e429680008073001401f86db007227e497d898280cf01640fd85271ad101766df805c80cb00142184063839a033a00ac3bf00290186009834a80a7014c102405f80260332010c63b0041016e1f180f6802f005c17d805b013a1b3c00980a70d863ca200bc2fb00b6027466f8b1917da01f400b405ba9ba016c1dc82fb161604e425f866f295220cc39792d1157d016e363815b05f61b3c009869680b300140f6812503ca07ac0f686d900023f04869823d23b63f543518fca809f0f0410480b127990126009854c808f0014a6c819c807f001436d89f48073001491440338cae053a016c01301e500a62958072804f266400c89f8804b04a46df818680471b0486c9289080d007e36c86e50376074497140038006008c012801f00ba06640e7401f804e06640018dbf004a008c00f4027804a000c0168027060600fc7be8fdf05460dec0814027805206bc9018029035e009a016c013005206bc0798005004a000c3738033005a0b74088933f024a082401c8074805b00cc01481af0dce004c07980050006008c24082e505aa0b5c10481c5008e283439486d91eda3bcc0168f66808f00cc00282e505aa0b5c01481af002603cc0128003007301f40e18e670d4639b2019c029035e1b9c0028003004a008c01982dd1efa0c0a019c2e50222199431f81508063261c4f98195135d00a6012800300460352012c0050cae06bc4348657033236ec0c1802507da00bc32980472981009632b81af041e00c40cc8dbb00b6004c0798003030600cc1ec802506ba05dc9d482690ca6069404686570332304439386a101e100960188033004a004c32b81af0052000c29280490ffe00e407d4049841e00c40098033004a195c0d785252312084c014800304d2021c01cc2dd009100961078657033236ec02d80130052000c0c181a3001a084410480a7028e478405580b510ca013c2bc849b004a3a12019c20f006205d432b81991b76016c0d780030026060c01981a3001a084410483dd25965384064818d05ba0fac045828f113a09a2019c0f3041e071401c807d006500e6092812f22c61ca47b740318e4e004c32b81af01e606646dd80290006008c0c1848102a600e4506812f00be00bc01881c50e523d8c7b68e5b00b23d9a02fca0d033212040d18653038a1ca49d48f631eda3d9c03080848073195c0cc8dbb0052000c0c1803907da00bc32993a90c3100e60098657035e03cc03e8003006704941bb806280630f04108820900de50b2014c60b1b76195c32893f5006203ec13440258332199c32981990006060c01785c2800700940028013008a11b40018053030606340e48653006607d2012c013000a011423680350006014c0f580252882060c172802f00d900960128027800a00e2012c013035e0112001c013000a02940d78003042e004c00280a508ee004c002806718d20b540328088800700140098e8300260014a6c819d00ca0294029848108ee11b4079805f00d63c6c634880923da00940018227240600a40c980d104f63ccc7708f5b203202a401387ad286d00a600980f30046120409280770052046432480d7286e1ec43eb8190805300a413d8eed03a23bc2014cf0f1e0e3bbc0148f0880ef01dc13d8ebb1dbe144c77240779dd63af42898ee680bf004c16e8053000a029423b820f29b20674032807711a6191403c835d2322059c02f407981e61b9c1bb8c41024a) (ReplayFast.packedGroup 5 0x824037800b038e0bbc1bd83c101860b7402d80bd0302070437f86e30bc5002e0d78009842204fc104806f001a002400181cd001600743a780250cae14ac02e4025839a071c07086570049007600580cb042204fc104806f039a077402781c680170f74065800d039a029c014807f0006002a004c009039a004405381cb0065002600880310082072c018800906f60734a4c81e104220052004c0310082005c0e683c128fe00c402081cb2932463c00482dd041a0052004c0310082072c0e68079078251fca4c918f0032000c03e80370d023afc71f81d31dc5000e00481cb0032000c5c2801d0072084c01a803d013200fc01d83770c920fb4810403b8032000c01c8213007600f4091828902e100fe00c8f4320c619240af403d807200ec001801d10f2005201cc1cd00e600f40088184803b00240d780090396007437386b30d9e00e490187648073007436786e700060734034927300da095200ec003039a00ec0238039000600ec00a801d0d9d00ee0d78008802b11d400c82428007000c004c1cd0089000e004800d0006072c0004003839a0824908880700120dd417d800d030600e4029803f05ba075c00183ed00c500261088209039a00240228807035e014c0359211002a0b740eb8003177500e60e681cb008900be006868100710026104800d0076073440380090d0200bc01cc8af01063b22017c209039a01141088077100e0f7402b806d04aa06bc6be40098012082416e80868057003464d802b00ca00bc3378af102722adc968907b01bd009e1e38093048e020200bc183002d006600c80270026017c5114027841e00e40138019002209d458880eb157900e600c801100a20b7457040278032004458b40198032004c0138a92803300640098039004f009c0ee94a3024500e60218a54804f004c00c8039009601343b18027106e4a8c549855f035e048a025ca5525f630e201ccc33008633a2013c75f0ec61d3441b8027077e4a9484f8c32804f2a4c61c807f010a00e4013401980960b7400c404b802604aa00cc05118e6528c97d8c6f03ba31b200bc1990031000600b8000805700ac000402980b2012a002c00500b200a2043c00501910216132800080ff01fc0004083800a06ca040c059049101f6146800080f700147284079800a096a03bc00503bd01d600293f280e70014a6c406d800a31a2035c00519790196a72800080af0164a364051a8860002026d38f0001010e9e08000807f01640fb403981720002017c4bf0001009e0938000804701f4000401f800a0b9200cc059031900561088209001a0f041bd80b1279a15d4065800f03b607bc0fa40118086)) (q (ReplayFast.packedGroup 4 0xc1f68343004202c41d940038006047400a4009801a003c36780090006004400b83751936006c73781d51e51006e00482130272010c0b440178d9e00241098f9b02723c740b0804301390056367800904260a240388f2880230f6402b9377042208240fd81cd07da0fa41a1802123c6007a000c00f001a0f6402b821126ee08240fd81cd012600041f483430766041c167801e80030024109804900220aac1568fdf03f20004015401180120124104821300ea00441f58017000200ba008c003001251fc6df80ad2316006a007c00d26ee084410481fb001207341e0837b04aa0bbc00782fd00b6009c04d93d8801b00645c280090426000c0068011002a2a8454d86490d86008c72681751c91005600c80110012000c721807f004606bc591822d165d004600c8009042604f2006c01107b2002400183c110f20dec177800f281e4f841ad85e3001a50440118d0d220900461bb800d803200245c2821315364bec59940098012002e03f800300a900260d78009001600340e5800900160054030823d05de0dec00883c1039a5264878918f06521d949c5834f033500361e083ad0126072c0d7801506f6065c030400b839a083c00880a68013073400680090016072c053400b80120844104800d039a002c0e5807b01cd002e10881cd027e) (ReplayFast.packedGroup 2 0x802d035e195c0008005000600b40d780070421001600080030026030401681af019608441ee93770306019c0028dbf092a002402281448013000401681af0cad000e0008019002628d2000c00b035e048c383820f001e00341ec805726ee084410481fb039a000400483c305ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27669 : (runProg 6 (evenMask 217) (s27669,get4 s27669 0) p27669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h63 h64 h80 h84 h88 h96 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,Z7580,(R u1 Z3 1)⟩,⟨Z671,Z4863,Z671,Z671⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z160,Z4104,Z160,Z160⟩,⟨(R Z1014 u24 24),Z5014,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1924,Z5608,Z1924,Z1924⟩,⟨(R (R Z2784 u120 120) u126 126),Z6809,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z331,Z4343,Z331,Z331⟩,⟨Z1321,(R Z5136 u126 126),Z1321,Z1321⟩,⟨(R u108 Z2173 108),(R (R Z5970 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z505,Z4738,Z505,Z505⟩,⟨(R u96 Z1451 96),Z5280,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2332 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3509,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7720,(R u65 Z32 65)⟩,⟨(R Z773 u80 80),Z4912,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,(R (R Z5465 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2586 49),Z6660,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4164,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1121 u24 24),Z5060,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,Z5638,Z1963,Z1963⟩,⟨(R u56 Z2843 56),(R Z6855 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z376 u24 24),Z4452,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1348,(R Z5194 u84 84),Z1348,Z1348⟩,⟨(R u108 Z2219 108),Z6020,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3321,(R (R Z7194 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z539,(R Z4766 u126 126),Z539,Z539⟩,⟨(R u93 Z1489 93),(R Z5321 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6341 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3581,(R (R Z7444 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7782,(R u65 Z65 65)⟩,⟨Z906,(R Z4942 u84 84),Z906,Z906⟩,⟨Z1824,(R Z5501 u126 126),Z1824,Z1824⟩,⟨Z2628,(R (R Z6733 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z265,(R (R Z4224 u39 39) u103 103),Z265,Z265⟩,⟨Z1167,(R Z5082 u84 84),Z1167,Z1167⟩,⟨(R u56 Z2047 56),(R (R Z5753 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z2959 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4589 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨(R u108 Z2281 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3375,(R Z7282 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z559,(R Z4792 u84 84),Z559,Z559⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5350 u84 84) u126 126),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u108 Z2467 108),(R Z6400 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3651,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4044 u126 126),Z7840,(R u1 Z102 1)⟩,⟨Z979,Z4967,Z979,Z979⟩,⟨Z1851,(R Z5549 u126 126),Z1851,Z1851⟩,⟨(R u113 Z2720 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z295,(R (R Z4305 u84 84) u126 126),Z295,Z295⟩,⟨(R u96 (R u88 Z1235 88) 96),(R (R Z5107 u39 39) u103 103),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R u109 Z2110 109),(R Z5805 u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 Z3018 63),Z6984,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z483,(R (R Z4632 u39 39) u103 103),Z483,Z483⟩,⟨Z1412,(R Z5245 u126 126),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6212,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,Z7356,Z3456,Z3456⟩⟩,⟨⟨Z594,Z4821,Z594,Z594⟩,⟨(R u93 Z1591 93),(R (R Z5388 u84 84) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6502,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3715,Z7492,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,Z7606,(R u65 Z20 65)⟩,⟨(R Z718 u80 80),(R Z4874 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,(R (R Z5435 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z164,(R Z4128 u84 84),Z164,Z164⟩,⟨(R u93 Z1076 93),Z5024,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,(R Z5615 u126 126),Z1940,Z1940⟩,⟨(R u63 (R u56 Z2789 56) 63),Z6831,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z347,(R Z4364 u126 126),Z347,Z347⟩,⟨Z1328,(R (R Z5157 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u108 Z2178 108),Z5978,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7119,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z509,Z4744,Z509,Z509⟩,⟨(R u29 Z1470 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3531,(R (R Z7418 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7735,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4921 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R (R Z5473 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z6672 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4184 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1132 88),(R (R Z5065 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1972,Z5666,Z1972,Z1972⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6871,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z380,(R Z4507 u126 126),Z380,Z380⟩,⟨Z1355,(R Z5199 u84 84),Z1355,Z1355⟩,⟨(R u108 Z2223 108),Z6036,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3328,(R (R Z7199 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z544,Z4771,Z544,Z544⟩,⟨(R u93 Z1493 93),(R Z5330 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3613,(R (R Z7451 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,Z7794,(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R Z4946 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6758,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z275,(R Z4247 u126 126),Z275,Z275⟩,⟨(R Z1172 u24 24),Z5089,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2052 u39 39),(R (R Z5762 u39 39) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2992,(R (R Z6941 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z455,Z4596,Z455,Z455⟩,⟨Z1394,Z5225,Z1394,Z1394⟩,⟨(R u108 Z2290 108),Z6138,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3393,(R (R Z7299 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z563,Z4800,Z563,Z563⟩,⟨(R u93 Z1532 93),(R Z5356 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6416,Z2475,Z2475⟩,⟨Z3658,(R (R Z7477 u16 16) u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R Z7847 u64 64),(R u65 Z116 65)⟩,⟨(R Z986 u84 84),Z4973,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u108 Z1855 108),Z5554,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2736 56),(R (R Z6787 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R u29 Z1255 29),(R Z5113 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R (R (R Z5821 u39 39) u103 103) u126 126),Z2133,Z2133⟩,⟨(R Z3049 u124 124),Z7011,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z491,Z4651,Z491,Z491⟩,⟨(R u60 Z1417 60),Z5252,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),Z6228,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,Z7386,Z3463,Z3463⟩⟩,⟨⟨(R u108 Z601 108),Z4829,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R (R (R Z5395 u39 39) u84 84) u103 103) u126 126),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2516 113),Z6516,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3721,Z7516,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R Z7626 u64 64),(R u65 Z24 65)⟩,⟨Z722,(R (R (R Z4881 u39 39) u103 103) u126 126),Z722,Z722⟩,⟨Z1755,(R Z5441 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6608,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z172,Z4144,Z172,Z172⟩,⟨Z1091,(R (R Z5031 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1948,Z5620,Z1948,Z1948⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6838 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4390 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1333,(R (R Z5165 u39 39) u103 103),Z1333,Z1333⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7146,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z513,(R Z4752 u84 84),Z513,Z513⟩,⟨(R u29 Z1475 29),(R Z5301 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,(R (R Z7435 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,Z7743,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4927,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),(R Z5479 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z6693,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1136 88),(R Z5071 u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1976,(R (R Z5680 u39 39) u103 103),Z1976,Z1976⟩,⟨(R Z2916 u61 61),(R Z6877 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4558 u39 39) u103 103),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1359,(R Z5203 u84 84),Z1359,Z1359⟩,⟨Z2241,Z6060,Z2241,Z2241⟩,⟨Z3337,Z7209,Z3337,Z3337⟩⟩,⟨⟨Z548,Z4777,Z548,Z548⟩,⟨(R u93 Z1498 93),(R Z5335 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6360,Z2435,Z2435⟩,⟨Z3635,(R (R Z7458 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z4011,(R Z7807 u64 64),Z88⟩,⟨Z934,Z4954,Z934,Z934⟩,⟨(R Z1840 u44 44),Z5525,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6766,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z284,(R Z4258 u84 84),Z284,Z284⟩,⟨(R u88 Z1178 88),(R (R Z5094 u39 39) u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5777 u126 126),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z2996 u124 124),Z6946,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z466,(R Z4614 u126 126),Z466,Z466⟩,⟨Z1402,Z5229,Z1402,Z1402⟩,⟨(R (R u108 Z2294 108) u124 124),Z6152,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3417,(R (R Z7305 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z568,Z4806,Z568,Z568⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5373 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2494 49),Z6432,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3675,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z4982,Z993,Z993⟩,⟨(R u108 Z1861 108),(R (R Z5561 u39 39) u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2749 56),(R (R Z6791 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z314,Z4331,Z314,Z314⟩,⟨(R u93 Z1286 93),Z5120,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2158 u44 44),(R Z5841 u126 126),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3061 60),Z7062,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z497,Z4676,Z497,Z497⟩,⟨Z1427,(R (R Z5269 u39 39) u103 103),Z1427,Z1427⟩,⟨(R u109 Z2322 109),Z6264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R (R Z7398 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u108 Z611 108),(R Z4836 u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5406 u84 84) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3737,Z7522,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,Z7689,(R u65 Z28 65)⟩,⟨Z750,Z4904,Z750,Z750⟩,⟨Z1760,Z5448,Z1760,Z1760⟩,⟨Z2575,Z6624,Z2575,Z2575⟩⟩,⟨⟨Z182,Z4156,Z182,Z182⟩,⟨(R Z1116 u24 24),(R Z5049 u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1957,(R (R Z5627 u39 39) u103 103),Z1957,Z1957⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6847 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z357,Z4424,Z357,Z357⟩,⟨Z1341,(R Z5176 u126 126),Z1341,Z1341⟩,⟨(R Z2212 u44 44),Z6008,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩,⟨⟨Z522,Z4756,Z522,Z522⟩,⟨(R u93 Z1485 93),(R Z5317 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3570,(R (R Z7440 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7758 u64 64),(R u1 Z45 1)⟩,⟨Z894,(R Z4935 u126 126),Z894,Z894⟩,⟨Z1818,(R (R (R Z5486 u39 39) u103 103) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6708 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,Z4215,Z261,Z261⟩,⟨Z1146,(R Z5078 u84 84),Z1146,Z1146⟩,⟨Z2043,Z5688,Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z6903,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4564,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨(R u108 Z2273 108),Z6080,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3357,Z7257,Z3357,Z3357⟩⟩,⟨⟨Z555,(R Z4786 u84 84),Z555,Z555⟩,⟨(R u29 Z1507 29),(R Z5343 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6386,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3642,(R (R Z7463 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4020 u39 39) u103 103),(R Z7817 u64 64),(R u1 Z92 1)⟩,⟨Z958,Z4960,Z958,Z958⟩,⟨(R u108 Z1846 108),Z5542,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6776,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z288,(R Z4277 u84 84),Z288,Z288⟩,⟨(R u88 Z1184 88),(R Z5100 u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2083,(R (R Z5791 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6954,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z472,(R (R Z4624 u39 39) u103 103),Z472,Z472⟩,⟨Z1408,Z5238,Z1408,Z1408⟩,⟨(R u45 Z2302 45),Z6180,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3451,Z7330,Z3451,Z3451⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4816,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5380 u84 84) u126 126),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2508 113),(R Z6446 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3707,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4092 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1003,(R (R Z4994 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1867,(R Z5575 u126 126),Z1867,Z1867⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4337 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1304,Z5128,Z1304,Z1304⟩,⟨(R u108 Z2164 108),Z5958,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7074 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z501,Z4734,Z501,Z501⟩,⟨(R Z1434 u32 32),(R Z5275 u126 126),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2328 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,(R (R Z7403 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4847 u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5422,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3760,(R Z7560 u64 64),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,Z7582,(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R Z4866 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1723,(R Z5429 u126 126),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6572,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z161,(R Z4115 u126 126),Z161,Z161⟩,⟨(R Z1015 u24 24),(R Z5019 u126 126),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1934,(R (R Z5609 u39 39) u103 103),Z1934,Z1934⟩,⟨(R Z2785 u126 126),Z6812,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z334,Z4351,Z334,Z334⟩,⟨Z1322,Z5148,Z1322,Z1322⟩,⟨(R u108 Z2174 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7084,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z506,Z4739,Z506,Z506⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5283 u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3512,(R (R Z7412 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R Z7722 u64 64),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),(R (R Z4913 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1787 u39 39),Z5466,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6662,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4167,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1122 88),Z5061,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1968,(R Z5645 u126 126),Z1968,Z1968⟩,⟨(R u56 Z2846 56),Z6861,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4487,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1350,(R Z5195 u84 84),Z1350,Z1350⟩,⟨(R u108 Z2220 108),Z6024,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3323,(R (R Z7196 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z541,(R Z4768 u84 84),Z541,Z541⟩,⟨(R u93 Z1490 93),(R Z5322 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3589,(R (R Z7445 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,Z7784,(R u65 Z66 65)⟩,⟨Z907,(R Z4943 u84 84),Z907,Z907⟩,⟨Z1825,Z5511,Z1825,Z1825⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6749 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z267,Z4227,Z267,Z267⟩,⟨(R Z1169 u24 24),(R Z5083 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R u60 Z2962 60),(R (R Z6937 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4591 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5217,Z1389,Z1389⟩,⟨(R u108 Z2283 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3382,(R Z7291 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z560,(R Z4794 u84 84),Z560,Z560⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5353 u84 84),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨Z2469,Z6406,Z2469,Z2469⟩,⟨Z3653,(R (R Z7474 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R Z7841 u64 64),(R u1 Z103 1)⟩,⟨(R Z983 u84 84),Z4970,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u108 Z1852 108),(R (R Z5551 u39 39) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2726 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z296,(R (R Z4306 u84 84) u126 126),Z296,Z296⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5108,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u109 Z2115 109),(R Z5809 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6987,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z486,(R (R (R Z4642 u39 39) u103 103) u126 126),Z486,Z486⟩,⟨Z1413,Z5249,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6216,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7368,Z3458,Z3458⟩⟩,⟨⟨(R u108 Z595 108),(R Z4824 u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1593 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),Z6504,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3716,Z7495,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7611 u64 64),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),(R (R Z4876 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1737,Z5436,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,Z4130,Z165,Z165⟩,⟨(R u93 Z1077 93),(R Z5027 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R (R Z5617 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u56 Z2791 56),Z6833,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4372,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,Z5158,Z1329,Z1329⟩,⟨Z2180,Z5980,Z2180,Z2180⟩,⟨(R Z3183 u61 61),Z7120,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z510,Z4746,Z510,Z510⟩,⟨(R u29 Z1471 29),(R (R (R Z5290 u39 39) u103 103) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3533,(R (R Z7421 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7736,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4922,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1800,Z5474,Z1800,Z1800⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4190 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1133 88),Z5066,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1973,(R (R Z5672 u39 39) u103 103),Z1973,Z1973⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6872,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4508 u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1356,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1356,Z1356⟩,⟨(R u108 Z2224 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3331,(R (R Z7200 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z545,Z4772,Z545,Z545⟩,⟨(R u93 Z1494 93),(R Z5331 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6350,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3620,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3988 u84 84),Z7803,(R u65 Z70 65)⟩,⟨(R Z931 u84 84),(R (R Z4950 u84 84) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1834,Z5516,Z1834,Z1834⟩,⟨(R u56 Z2647 56),Z6759,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z276,(R Z4253 u84 84),Z276,Z276⟩,⟨(R Z1173 u24 24),Z5090,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2067,(R (R Z5763 u39 39) u103 103),Z2067,Z2067⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6943 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z459,Z4602,Z459,Z459⟩,⟨Z1395,Z5226,Z1395,Z1395⟩,⟨(R (R u108 Z2291 108) u124 124),Z6140,(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3394,(R (R Z7301 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨Z564,Z4803,Z564,Z564⟩,⟨(R u93 Z1534 93),(R Z5357 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u108 Z2478 108),Z6420,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3671,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4065,Z7849,(R u65 Z117 65)⟩,⟨Z988,Z4974,Z988,Z988⟩,⟨(R u108 Z1858 108),(R Z5557 u126 126),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2744,(R (R Z6788 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z302,Z4319,Z302,Z302⟩,⟨(R u29 Z1266 29),Z5117,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,(R (R Z5823 u39 39) u103 103),Z2136,Z2136⟩,⟨(R (R Z3050 u124 124) u127 127),Z7025,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z492,Z4655,Z492,Z492⟩,⟨Z1421,Z5253,Z1421,Z1421⟩,⟨(R u109 Z2318 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3464,(R Z7387 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z605,(R (R Z4830 u39 39) u103 103),Z605,Z605⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5397 u84 84),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2517 113),Z6518,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3722,Z7517,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,Z7628,(R u65 Z25 65)⟩,⟨Z724,Z4884,Z724,Z724⟩,⟨Z1756,Z5445,Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6612,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,Z4149,Z174,Z174⟩,⟨Z1095,(R (R (R Z5034 u39 39) u103 103) u126 126),Z1095,Z1095⟩,⟨Z1949,(R Z5623 u126 126),Z1949,Z1949⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6839,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4392 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,(R (R Z5166 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2209,Z5998,Z2209,Z2209⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7166 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,Z4753,Z515,Z515⟩,⟨(R u29 Z1477 29),(R Z5305 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3563,(R (R Z7436 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,Z7746,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4928,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5481 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4198,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1137 88),(R Z5073 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2030,(R (R Z5681 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R Z6880 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,(R (R Z4559 u39 39) u103 103),Z392,Z392⟩,⟨Z1360,(R (R Z5206 u84 84) u126 126),Z1360,Z1360⟩,⟨(R u108 Z2269 108),Z6070,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3339,Z7240,Z3339,Z3339⟩⟩,⟨⟨Z550,Z4779,Z550,Z550⟩,⟨(R u93 Z1499 93),(R (R Z5338 u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6378,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3637,(R (R Z7459 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4016,Z7809,(R u1 Z89 1)⟩,⟨Z936,Z4957,Z936,Z936⟩,⟨(R Z1842 u44 44),Z5526,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6770,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z285,(R Z4260 u84 84),Z285,Z285⟩,⟨(R u88 Z1179 88),Z5095,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5781 u126 126),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6949,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z469,(R Z4615 u126 126),Z469,Z469⟩,⟨Z1404,Z5230,Z1404,Z1404⟩,⟨(R u45 Z2297 45),(R Z6166 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3422,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z573,Z4808,Z573,Z573⟩,⟨(R u29 Z1567 29),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3677,(R (R Z7484 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,(R (R Z4983 u39 39) u103 103),Z997,Z997⟩,⟨(R u108 Z1862 108),(R (R (R Z5564 u39 39) u103 103) u126 126),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2750 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z317,Z4332,Z317,Z317⟩,⟨(R u93 Z1287 93),Z5121,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2159 u44 44),(R Z5845 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3067 60),Z7066,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z498,(R Z4687 u126 126),Z498,Z498⟩,⟨(R u60 Z1428 60),Z5270,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2323 109),Z6272,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,(R (R Z7400 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4841 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5410 u84 84) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6536,Z2522,Z2522⟩,⟨Z3756,Z7533,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,Z7706,(R u65 Z29 65)⟩,⟨Z767,Z4906,Z767,Z767⟩,⟨Z1761,Z5449,Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R Z6628 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,(R (R Z4159 u39 39) u103 103),Z185,Z185⟩,⟨(R Z1117 u24 24),(R Z5057 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1960,(R (R (R Z5630 u39 39) u103 103) u126 126),Z1960,Z1960⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6848,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z360,Z4435,Z360,Z360⟩,⟨Z1344,(R Z5181 u126 126),Z1344,Z1344⟩,⟨(R Z2214 u44 44),Z6012,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,(R (R Z7188 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z525,Z4758,Z525,Z525⟩,⟨(R u93 Z1486 93),(R Z5318 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3572,(R (R Z7441 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7771,(R u65 Z62 65)⟩,⟨Z896,(R Z4938 u84 84),Z896,Z896⟩,⟨Z1819,(R Z5492 u126 126),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6712 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,Z4219,Z262,Z262⟩,⟨Z1148,(R Z5079 u84 84),Z1148,Z1148⟩,⟨(R u56 Z2044 56),(R Z5691 u126 126),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z6921,Z2946,Z2946⟩⟩,⟨⟨Z406,Z4565,Z406,Z406⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨(R u108 Z2275 108),Z6084,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩,⟨⟨Z556,(R Z4789 u84 84),Z556,Z556⟩,⟨(R u29 Z1508 29),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6388,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3644,(R (R Z7464 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4023,Z7833,(R u1 Z99 1)⟩,⟨Z959,Z4961,Z959,Z959⟩,⟨Z1847,(R (R Z5543 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6777,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,(R Z4280 u84 84),Z291,Z291⟩,⟨Z1200,Z5103,Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R (R (R Z5794 u39 39) u103 103) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6955,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z475,(R (R Z4627 u39 39) u103 103),Z475,Z475⟩,⟨Z1409,(R (R Z5239 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z6192,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3452,Z7345,Z3452,Z3452⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4817,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2509 113),(R Z6448 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3708,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,⟨Z1004,Z4996,Z1004,Z1004⟩,⟨(R u109 Z1905 109),(R Z5579 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6801,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4338 u39 39) u103 103),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨(R u108 Z2165 108),Z5960,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z502,(R Z4735 u84 84),Z502,Z502⟩,⟨(R u96 Z1440 96),(R (R Z5277 u39 39) u103 103),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2329,(R (R Z6298 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3500,(R (R Z7405 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4859,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5423 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3761,(R Z7563 u64 64),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z7583,(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R (R Z4868 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1734,Z5433,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6578,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z162,Z4123,Z162,Z162⟩,⟨(R u29 Z1044 29),(R (R Z5021 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5610,Z1936,Z1936⟩,⟨(R (R Z2786 u120 120) u126 126),Z6813,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z340,(R Z4362 u126 126),Z340,Z340⟩,⟨Z1323,(R (R Z5149 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u108 Z2176 108),Z5974,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7096,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z507,Z4742,Z507,Z507⟩,⟨(R u29 Z1468 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3527,(R (R Z7415 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7724,Z35⟩,⟨Z776,Z4916,Z776,Z776⟩,⟨(R Z1788 u39 39),Z5467,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4182 u126 126),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1124 88),Z5063,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1969,Z5663,Z1969,Z1969⟩,⟨(R u56 Z2852 56),(R Z6862 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4492,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1353,(R Z5196 u84 84),Z1353,Z1353⟩,⟨(R u108 Z2221 108),(R Z6026 u64 64),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3325,(R (R Z7197 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z542,Z4769,Z542,Z542⟩,⟨(R u93 Z1491 93),(R (R Z5325 u84 84) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6344 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3591,(R (R Z7447 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z7785,(R u65 Z67 65)⟩,⟨Z908,(R (R (R Z4944 u39 39) u84 84) u103 103),Z908,Z908⟩,⟨Z1828,Z5512,Z1828,Z1828⟩,⟨(R u60 Z2637 60),Z6755,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z269,Z4231,Z269,Z269⟩,⟨(R Z1170 u24 24),(R (R Z5086 u84 84) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u56 Z2049 56),(R Z5759 u126 126),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2963,(R (R Z6938 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4592 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R Z5220 u126 126),Z1391,Z1391⟩,⟨(R u108 Z2286 108),Z6126,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3385,(R (R Z7293 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z561,(R (R Z4797 u84 84) u126 126),Z561,Z561⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5354 u84 84),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u108 Z2472 108),Z6408,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3654,(R (R Z7475 u16 16) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R Z7842 u64 64),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),(R (R Z4971 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u108 Z1853 108),Z5552,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2731,(R (R Z6784 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z297,(R (R Z4308 u84 84) u126 126),Z297,Z297⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),Z5109,(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6990,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z488,(R (R (R Z4643 u39 39) u103 103) u126 126),Z488,Z488⟩,⟨Z1415,(R (R Z5250 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u109 Z2315 109),Z6220,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,Z7371,Z3460,Z3460⟩⟩,⟨⟨Z599,Z4826,Z599,Z599⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3718,Z7496,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z7622 u64 64),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),(R (R Z4877 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1749,Z5437,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6600 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z166,Z4132,Z166,Z166⟩,⟨(R u93 Z1082 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z5618,Z1945,Z1945⟩,⟨(R u63 (R u56 Z2792 56) 63),Z6834,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R Z349 u103 103),Z4373,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,Z5159,Z1330,Z1330⟩,⟨Z2182,Z5986,Z2182,Z2182⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7122,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z511,(R Z4749 u126 126),Z511,Z511⟩,⟨(R u29 Z1473 29),Z5293,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3536,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R Z7740 u64 64),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4923,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1801,Z5475,Z1801,Z1801⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4191 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1134 88),Z5067,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1974,Z5674,Z1974,Z1974⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6873 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z385 88),Z4555,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1357,(R Z5201 u84 84),Z1357,Z1357⟩,⟨(R u108 Z2225 108),Z6052,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3333,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z546,Z4774,Z546,Z546⟩,⟨(R u93 Z1495 93),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6352,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3632,(R (R Z7453 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,Z7805,(R u65 Z71 65)⟩,⟨(R Z932 u84 84),Z4952,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,Z5523,Z1837,Z1837⟩,⟨(R u60 Z2648 60),Z6761,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z277,(R Z4254 u84 84),Z277,Z277⟩,⟨(R u88 Z1175 88),Z5092,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2069,(R (R (R Z5766 u39 39) u103 103) u126 126),Z2069,Z2069⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6944 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z460,Z4603,Z460,Z460⟩,⟨Z1396,(R (R Z5227 u39 39) u103 103),Z1396,Z1396⟩,⟨(R (R u108 Z2292 108) u124 124),Z6146,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3395,(R (R Z7303 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z565,Z4804,Z565,Z565⟩,⟨(R u29 Z1564 29),(R Z5358 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2485 u80 80),Z6426,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3672,(R (R Z7480 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R Z7851 u64 64),(R u65 Z118 65)⟩,⟨Z991,(R Z4977 u126 126),Z991,Z991⟩,⟨(R u108 Z1859 108),(R (R Z5559 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2747 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z305,Z4322,Z305,Z305⟩,⟨(R u29 Z1267 29),Z5118,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2156,(R (R (R Z5826 u39 39) u103 103) u126 126),Z2156,Z2156⟩,⟨(R u60 Z3054 60),Z7047,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z495,Z4656,Z495,Z495⟩,⟨(R u60 Z1422 60),(R Z5256 u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),Z6256,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,Z7393,Z3465,Z3465⟩⟩,⟨⟨(R u108 Z606 108),Z4831,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5401 u84 84) u126 126),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2518 113),Z6520,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3733,Z7519,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R Z7629 u64 64),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R Z4887 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1757,(R (R Z5446 u39 39) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2557 113),Z6616,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,Z4151,Z176,Z176⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨Z1951,(R (R Z5625 u39 39) u103 103),Z1951,Z1951⟩,⟨(R (R Z2835 u120 120) u127 127),Z6842,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z353,(R Z4415 u126 126),Z353,Z353⟩,⟨Z1336,(R (R Z5167 u39 39) u103 103),Z1336,Z1336⟩,⟨(R Z2210 u44 44),Z6000,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7167,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z518,Z4754,Z518,Z518⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5313 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2359 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3564,(R (R Z7438 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7754,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4929 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R (R Z5482 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2613 113),(R Z6700 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z4200,Z244,Z244⟩,⟨Z1138,(R Z5074 u84 84),Z1138,Z1138⟩,⟨Z2041,(R (R Z5682 u39 39) u103 103),Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R Z6882 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4560 u39 39) u103 103),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1368,Z5208,Z1368,Z1368⟩,⟨(R u108 Z2270 108),Z6072,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3351,Z7243,Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4782 u126 126),Z551,Z551⟩,⟨(R u29 Z1505 29),(R Z5340 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6380,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3639,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4018 u39 39) u103 103),(R Z7811 u64 64),(R u1 Z90 1)⟩,⟨Z941,(R (R Z4958 u39 39) u103 103),Z941,Z941⟩,⟨(R Z1844 u44 44),Z5527,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6771,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z286,(R Z4266 u84 84),Z286,Z286⟩,⟨(R u88 Z1180 88),Z5096,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5789 u39 39) u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2999,Z6950,Z2999,Z2999⟩⟩,⟨⟨Z470,(R Z4616 u126 126),Z470,Z470⟩,⟨Z1406,(R Z5233 u126 126),Z1406,Z1406⟩,⟨(R u45 Z2298 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3424,Z7318,Z3424,Z3424⟩⟩,⟨⟨Z579,(R Z4811 u126 126),Z579,Z579⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5375 u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3689,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,(R Z4989 u126 126),Z998,Z998⟩,⟨Z1863,Z5567,Z1863,Z1863⟩,⟨Z2752,Z6793,Z2752,Z2752⟩⟩,⟨⟨Z321,Z4334,Z321,Z321⟩,⟨(R u93 Z1292 93),Z5122,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2160 u44 44),(R Z5855 u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7068 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z499,(R Z4703 u126 126),Z499,Z499⟩,⟨(R u60 Z1429 60),Z5271,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R (R Z7401 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4842,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5419,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3758,Z7552,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3859,Z7718,(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z4907,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1762,(R Z5452 u126 126),Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6656,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4160 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1118 u24 24),Z5058,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1961,Z5632,Z1961,Z1961⟩,⟨(R (R Z2839 u103 103) u127 127),Z6850,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z366,Z4447,Z366,Z366⟩,⟨Z1345,(R Z5185 u126 126),Z1345,Z1345⟩,⟨Z2215,Z6014,Z2215,Z2215⟩,⟨Z3319,(R (R Z7191 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z531,(R (R Z4760 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1487 93),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R (R Z6338 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3575,(R (R Z7442 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7774,(R u65 Z63 65)⟩,⟨Z900,(R Z4939 u84 84),Z900,Z900⟩,⟨Z1821,Z5494,Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,(R (R Z4222 u39 39) u103 103),Z263,Z263⟩,⟨Z1161,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1161,Z1161⟩,⟨Z2045,Z5693,Z2045,Z2045⟩,⟨(R u60 Z2957 60),Z6926,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4567,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,(R (R Z5214 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u108 Z2277 108),Z6092,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩,⟨⟨Z557,(R Z4790 u84 84),Z557,Z557⟩,⟨(R u29 Z1509 29),(R Z5345 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6392,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3645,(R (R Z7465 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4032,Z7838,(R u1 Z100 1)⟩,⟨Z960,(R Z4964 u126 126),Z960,Z960⟩,⟨(R u108 Z1849 108),Z5544,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2708 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,(R (R (R Z4282 u39 39) u84 84) u103 103),Z293,Z293⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5105,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u45 Z2090 45),Z5796,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3009 60),Z6956,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z476,(R (R Z4628 u39 39) u103 103),Z476,Z476⟩,⟨Z1410,Z5240,Z1410,Z1410⟩,⟨(R u45 Z2305 45),Z6204,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3454,Z7348,Z3454,Z3454⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4818 u39 39) u103 103),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5383 u84 84),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2510 113),Z6496,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3710,Z7490,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4099,Z158,Z158⟩,⟨Z1005,(R Z5000 u126 126),Z1005,Z1005⟩,⟨(R u109 Z1906 109),Z5589,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6805 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z328,(R (R Z4339 u39 39) u103 103),Z328,Z328⟩,⟨Z1309,(R (R Z5130 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2171,Z5964,Z2171,Z2171⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7078 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z503,Z4736,Z503,Z503⟩,⟨Z1442,Z5278,Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3505,(R (R Z7408 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4860 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5424,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6556,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3762,(R Z7565 u64 64),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R Z7587 u64 64),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4869,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1735,Z5434,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z163,Z4124,Z163,Z163⟩,⟨(R u93 Z1070 93),Z5023,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z5611,Z1937,Z1937⟩,⟨Z2787,(R Z6817 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z343,(R Z4363 u126 126),Z343,Z343⟩,⟨Z1327,Z5150,Z1327,Z1327⟩,⟨(R u108 Z2177 108),Z5976,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7118,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z508,(R (R Z4743 u39 39) u103 103),Z508,Z508⟩,⟨(R u29 Z1469 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2335 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3528,(R (R Z7417 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7732 u64 64),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4919 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z5471 u126 126),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4183 u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1127,Z5064,Z1127,Z1127⟩,⟨Z1971,(R (R Z5664 u39 39) u103 103),Z1971,Z1971⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6869,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4506 u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1354,(R Z5198 u84 84),Z1354,Z1354⟩,⟨(R u108 Z2222 108),Z6030,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,(R (R Z7198 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z543,Z4770,Z543,Z543⟩,⟨(R u93 Z1492 93),(R Z5328 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3596,(R (R Z7450 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R Z7786 u64 64),(R u65 Z68 65)⟩,⟨Z926,(R Z4945 u84 84),Z926,Z926⟩,⟨Z1830,(R (R Z5513 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6756,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z270,Z4235,Z270,Z270⟩,⟨(R Z1171 u24 24),Z5088,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u56 Z2050 56),(R (R Z5761 u39 39) u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2965,(R (R Z6940 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4595,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5222,Z1392,Z1392⟩,⟨(R (R u108 Z2289 108) u124 124),Z6132,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3392,(R (R Z7294 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z562,Z4799,Z562,Z562⟩,⟨(R u93 Z1531 93),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2473 108),Z6412,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3656,(R (R Z7476 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,(R Z7845 u64 64),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z4972,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1854,Z5553,Z1854,Z1854⟩,⟨Z2734,(R (R Z6785 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z299,Z4313,Z299,Z299⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7003,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z489,(R (R (R Z4644 u39 39) u103 103) u126 126),Z489,Z489⟩,⟨Z1416,Z5251,Z1416,Z1416⟩,⟨(R u109 Z2316 109),Z6224,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,Z7375,Z3462,Z3462⟩⟩,⟨⟨(R u108 Z600 108),Z4828,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3719,(R Z7500 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,Z7623,(R u65 Z23 65)⟩,⟨(R Z721 u80 80),(R (R Z4878 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1750,Z5438,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z6606,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z167,Z4136,Z167,Z167⟩,⟨(R u93 Z1083 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z5619,Z1946,Z1946⟩,⟨(R u56 Z2794 56),Z6837,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R Z350 u103 103),Z4374,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1332,(R Z5163 u126 126),Z1332,Z1332⟩,⟨Z2187,Z5992,Z2187,Z2187⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7126,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,Z4751,Z512,Z512⟩,⟨(R u29 Z1474 29),(R Z5296 u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2339 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3538,(R (R Z7434 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7742,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),Z5476,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6688 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4192 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1135 88),Z5068,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1975,(R Z5678 u126 126),Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z6874,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4557 u39 39) u103 103),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1358,(R Z5202 u84 84),Z1358,Z1358⟩,⟨Z2235,Z6058,Z2235,Z2235⟩,⟨Z3335,Z7205,Z3335,Z3335⟩⟩,⟨⟨Z547,(R (R Z4776 u39 39) u103 103),Z547,Z547⟩,⟨(R u93 Z1497 93),(R Z5334 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6358,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3633,(R (R Z7455 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z4001,Z7806,Z87⟩,⟨(R Z933 u84 84),Z4953,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1839 u44 44),(R (R Z5524 u39 39) u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6764 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z282,(R Z4256 u84 84),Z282,Z282⟩,⟨(R u88 Z1177 88),Z5093,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5772 u126 126),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z465,Z4604,Z465,Z465⟩,⟨Z1401,Z5228,Z1401,Z1401⟩,⟨(R (R u108 Z2293 108) u124 124),Z6148,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3399,(R (R Z7304 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z567,(R (R Z4805 u39 39) u103 103),Z567,Z567⟩,⟨(R u29 Z1565 29),(R (R Z5361 u84 84) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6428,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3674,(R (R Z7481 u16 16) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z4981,Z992,Z992⟩,⟨Z1860,(R (R Z5560 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u56 Z2748 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z308,Z4324,Z308,Z308⟩,⟨(R u93 Z1281 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2157 u44 44),(R (R (R Z5830 u39 39) u103 103) u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3056 60),Z7057,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z496,(R Z4667 u126 126),Z496,Z496⟩,⟨(R u60 Z1423 60),Z5268,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2320 109),Z6260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,Z7395,Z3467,Z3467⟩⟩,⟨⟨(R u108 Z607 108),Z4833,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z5403 u84 84),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2519 113),Z6524,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3735,(R Z7521 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R Z7632 u64 64),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R Z4896 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1759,Z5447,Z1759,Z1759⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z4152,Z178,Z178⟩,⟨Z1114,(R Z5045 u126 126),Z1114,Z1114⟩,⟨Z1954,(R (R Z5626 u39 39) u103 103),Z1954,Z1954⟩,⟨(R (R Z2836 u103 103) u120 120),Z6846,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z354,(R Z4416 u126 126),Z354,Z354⟩,⟨Z1337,(R (R (R Z5170 u39 39) u103 103) u126 126),Z1337,Z1337⟩,⟨(R Z2211 u44 44),Z6006,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),Z7180,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z519,Z4755,Z519,Z519⟩,⟨(R u93 Z1484 93),(R Z5314 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3566,(R (R Z7439 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7757,(R u1 Z44 1)⟩,⟨Z883,Z4931,Z883,Z883⟩,⟨(R Z1817 u103 103),(R (R Z5483 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6704,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4203,Z247,Z247⟩,⟨Z1140,(R Z5075 u84 84),Z1140,Z1140⟩,⟨(R u56 Z2042 56),(R (R (R Z5685 u39 39) u103 103) u126 126),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2933 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u88 Z398 88),Z4563,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1369,Z5209,Z1369,Z1369⟩,⟨(R u108 Z2272 108),Z6078,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3352,Z7245,Z3352,Z3352⟩⟩,⟨⟨Z554,(R Z4785 u84 84),Z554,Z554⟩,⟨(R u29 Z1506 29),(R Z5342 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6384,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3641,(R (R Z7462 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4019 u39 39) u103 103),(R Z7816 u64 64),(R u1 Z91 1)⟩,⟨Z957,Z4959,Z957,Z957⟩,⟨Z1845,(R Z5530 u126 126),Z1845,Z1845⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6774,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z287,(R Z4268 u84 84),Z287,Z287⟩,⟨(R u88 Z1181 88),Z5097,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2082 u120 120),(R (R Z5790 u39 39) u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6953,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z471,(R (R Z4623 u39 39) u103 103),Z471,Z471⟩,⟨Z1407,Z5237,Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,Z7323,Z3434,Z3434⟩⟩,⟨⟨(R Z586 u16 16),Z4814,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5377 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3691,(R (R Z7486 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4091 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,Z4993,Z999,Z999⟩,⟨(R u108 Z1864 108),(R Z5570 u126 126),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2754,Z6795,Z2754,Z2754⟩⟩,⟨⟨(R Z322 u39 39),Z4336,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1293 93),(R Z5125 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u44 44),Z5954,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z500,Z4733,Z500,Z500⟩,⟨(R u60 Z1433 60),Z5272,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2326 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3496,(R (R Z7402 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4844,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5421,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3759,(R Z7556 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,Z7719,(R u65 Z31 65)⟩,⟨(R Z772 u80 80),Z4909,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6658,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z189,Z4163,Z189,Z189⟩,⟨(R Z1119 u24 24),Z5059,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1962,(R Z5636 u126 126),Z1962,Z1962⟩,⟨(R u56 Z2841 56),Z6854,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4451,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1347,(R Z5193 u84 84),Z1347,Z1347⟩,⟨(R u108 Z2217 108),Z6016,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3320,(R (R Z7192 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z536,Z4761,Z536,Z536⟩,⟨(R u93 Z1488 93),(R Z5320 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3579,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7775 u64 64),(R u65 Z64 65)⟩,⟨Z901,(R Z4940 u84 84),Z901,Z901⟩,⟨Z1822,(R Z5497 u126 126),Z1822,Z1822⟩,⟨Z2626,Z6726,Z2626,Z2626⟩⟩,⟨⟨Z264,(R (R Z4223 u39 39) u103 103),Z264,Z264⟩,⟨Z1165,(R Z5081 u84 84),Z1165,Z1165⟩,⟨(R u56 Z2046 56),(R Z5696 u126 126),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z2958 60),Z6927,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4583 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨(R u108 Z2279 108),Z6096,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩,⟨⟨Z558,(R (R (R Z4791 u39 39) u84 84) u103 103),Z558,Z558⟩,⟨(R u29 Z1510 29),(R Z5347 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 Z2466 108),(R Z6398 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3649,(R (R Z7466 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4043 u126 126),(R Z7839 u64 64),(R u1 Z101 1)⟩,⟨Z962,Z4966,Z962,Z962⟩,⟨Z1850,Z5545,Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z294,(R Z4291 u84 84),Z294,Z294⟩,⟨(R u88 Z1230 88),Z5106,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u45 Z2095 45),(R Z5800 u126 126),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 Z3012 63),Z6983,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z478,(R (R Z4631 u39 39) u103 103),Z478,Z478⟩,⟨Z1411,Z5242,Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),Z6210,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3455,Z7351,Z3455,Z3455⟩⟩,⟨⟨Z593,Z4819,Z593,Z593⟩,⟨(R u93 Z1590 93),(R Z5384 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3712,Z7491,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨Z1009,(R (R Z5013 u39 39) u103 103),Z1009,Z1009⟩,⟨(R Z1920 u103 103),(R (R Z5590 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),Z6807,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z329,(R (R Z4340 u39 39) u103 103),Z329,Z329⟩,⟨Z1318,Z5133,Z1318,Z1318⟩,⟨Z2172,Z5968,Z2172,Z2172⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z504,Z4737,Z504,Z504⟩,⟨(R u96 Z1445 96),Z5279,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2331 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3506,(R (R Z7409 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4861,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5425,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3763,(R Z7566 u64 64),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27669 ok27669)
