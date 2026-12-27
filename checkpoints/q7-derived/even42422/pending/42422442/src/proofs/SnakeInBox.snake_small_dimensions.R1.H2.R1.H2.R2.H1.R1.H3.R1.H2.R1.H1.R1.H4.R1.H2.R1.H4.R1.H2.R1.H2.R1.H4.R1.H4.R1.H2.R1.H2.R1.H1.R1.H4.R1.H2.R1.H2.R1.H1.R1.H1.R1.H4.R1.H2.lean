import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s28625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 1368229) (lf 7084369465202851627036) (lf 1368229) (lf 1368229)) (node (lf 57729796874309) (lf 1071971068778758224) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 9076734923155465437220) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2885804043) (lf 12080930868) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 7084369475098456277038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 1107963581577822222) (lf 5436416017) (lf 5436416017)) (node (lf 65428660084791) (lf 8560181070686570725444) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 83418980840616371656237074) (lf 918828887084204048) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1405158271937314840) (lf 112163071557696) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510272537) (lf 1071939182068498454) (lf 6510272537) (lf 6510272537)) (lf 3514795)) (node (node (lf 1286173) (lf 6715398552731947221016) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 138001863180320) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 1044942872669356064) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205))) (node (node (node (lf 1335435) (lf 109955995164688) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 7822338307344378200092) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 666609712812425228) (lf 7181279307) (lf 7181279307)) (node (lf 13429720636300764741676) (lf 891813893100847160) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049483) (lf 918844288233209928) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638464533) (lf 8265096203806836424750) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 1044931880103510030) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204310192311) (lf 9003056051943247773766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 12080021520) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622745) (lf 123158724870216) (lf 12416622745) (lf 12416622745)) (node (lf 1007711) (lf 7674674279463350894614) (lf 1007711) (lf 1007711)) (lf 3424537)) (node (node (lf 12751913102) (lf 7822239225953552613400) (lf 12751913102) (lf 12751913102)) (node (lf 869299194305118384) (lf 1130533259848810532) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 1071986461069115424) (lf 1925351) (lf 1925351)) (lf 3490127))) (node (node (node (lf 11074117765) (lf 963859940656201752) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 7084360466799689891884) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 1098955282677235724) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 1071965574777389126) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3154255887) (lf 15033172003) (lf 3154255887) (lf 3154255887)) (node (lf 134702322458773) (lf 7822320306140008218676) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 1044916484389994516) (lf 134704470319253) (lf 134704470319253)) (lf 1007723)) (node (node (lf 10268893331) (lf 963880277192015888) (lf 10268893331) (lf 10268893331)) (node (lf 2056381) (lf 1130512367516958732) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1044925280483049504) (lf 1810525) (lf 1810525)) (lf 3309863)) (node (node (lf 319523) (lf 112160387203096) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 138001998282822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 936845490522816548) (lf 7315693605) (lf 7315693605)) (lf 3473761))) (node (node (node (lf 10134610055) (lf 10469531676) (lf 10134610055) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 109962706092076) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747527) (lf 7305793435686459179020) (lf 7449747527) (lf 7449747527)) (node (lf 16443662547) (lf 7305793459875714990136) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 1008889885857349648) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038389123694614) (lf 936845489449074708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445881521099197104318)) (node (node (lf 1677910037) (lf 6420169582758764707864) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 1130537656821645332) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 129754184122400) (lf 794719) (lf 794719)) (lf 3424567)) (node (node (lf 125906229502117) (lf 8264916049926136627228) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1130538758749208632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 8707745998485074772004) (lf 7047274535) (lf 7047274535)) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 1908903) (lf 100066027552796) (lf 1908903) (lf 1908903)) (node (lf 128106595147973) (lf 1130534363923857512) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908937) (lf 828759099599945766) (lf 1908937) (lf 1908937))) (node (node (lf 11476787339) (lf 900819985864613942) (lf 11476787339) (lf 11476787339)) (node (lf 12953460909) (lf 100067235512366) (lf 12953460909) (lf 12953460909)) (node (lf 5436448841) (lf 7231862345302922264590) (lf 5436448841) (lf 5436448841)) (node (lf 13798732086116386258998) (lf 8707800059272789360708) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 99516071190675) (lf 1144008871808172048) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 116561118134336) (lf 12416639157) (lf 12416639157)) (node (lf 5704851481) (lf 6789140491931134230550) (lf 5704851481) (lf 5704851481)) (lf 3260685)) (node (node (lf 85837127663781805736280076) (lf 8264925054926368129048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 138004547862560) (lf 1564847) (lf 1564847)) (node (lf 140752589668560) (lf 936857579513495584) (lf 140752589668560) (lf 140752589668560)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 1335312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 7896161312436369653788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 792716007184711692) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233580) (lf 1098979475960266808) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 112710479093893) (lf 1144024264971190339) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 8560172033800502018062) (lf 16309199059) (lf 16309199059)) (node (lf 17249001705) (lf 1153055658313941062) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822122132367603810436) (lf 954863182198259728) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515673) (lf 117661435084876) (lf 1515673) (lf 1515673)) (node (lf 104576584825608356753915930) (lf 1153029266813255702) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473693)) (node (node (lf 122058542596238) (lf 7379562404179991855128) (lf 122058542596238) (lf 122058542596238)) (node (lf 1153027620231119024) (lf 140754334023716) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 1108016358136594464) (lf 1990891) (lf 1990891)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 98967589650476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 7305649320498383061004) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 1044949474571255888) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95667109314694) (lf 17046986878) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 9371846808334429126708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 6125057704176870785044) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 12282175639) (lf 954875276826345488) (lf 12282175639) (lf 12282175639)) (node (lf 1466539) (lf 1130493676355878932) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 140748494503968) (lf 6241820749) (lf 6241820749)) (lf 3457325)) (node (node (lf 1466531) (lf 8265105198911463276568) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 130853695873134) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1098975077108449316) (lf 15906709733) (lf 15906709733)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 900827139401121836) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 9371864818334892130348) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407054918) (lf 8781541968785162420236) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16309182643) (lf 1153029269094957112) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 810733698323546128) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9371846809433940754486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 7305793440084505690132) (lf 135804653068487) (lf 135804653068487)) (lf 141304358772929)) (node (node (lf 31338296188949) (lf 7526974227183351070744) (lf 31338296188949) (lf 31338296188949)) (node (lf 12684992669) (lf 138000521674774) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 17181311008) (lf 1040479) (lf 1040479)) (lf 3359035)) (node (node (lf 56628540203047) (lf 7084333436405832597532) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 1130538759554515012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1153029267752779812) (lf 6912794663) (lf 6912794663)) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 83567380201488) (lf 1204357) (lf 1204357)) (node (lf 1515697) (lf 7822284264148849655836) (lf 1515697) (lf 1515697)) (node (lf 15638012103) (lf 1130537662727225452) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 140749300875302) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 954868679756505152) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282405043) (lf 105564793733166) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 8707601871202370748430) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 9076861041537218084932) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283283) (lf 954858784151683088) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 9371909865326282195008) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145536024) (lf 8560027923010472411158) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3490065)) (node (node (lf 121508719730829) (lf 7084360455804573614104) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 17180876832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827427) (lf 140750776483872) (lf 827427) (lf 827427)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 734172511369134104) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 747674506507845644) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307430383788) (lf 936856486444400708) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 918820095354028164) (lf 13691805772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740181) (lf 7527091336166825705524) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 1153052356020912142) (lf 16309182611) (lf 16309182611)) (node (lf 17248985273) (lf 9076861048134287851600) (lf 17248985273) (lf 17248985273))) (node (node (lf 7822230220957885309060) (lf 900825483422728208) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516123) (lf 123159530176596) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 9076843001849941131286) (lf 2056413) (lf 2056413)) (lf 3195173)) (node (node (lf 35736342732817) (lf 8265006119719660945432) (lf 35736342732817) (lf 35736342732817)) (node (lf 614467) (lf 1130512369261789222) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 792724804888477732) (lf 1990819) (lf 1990819)) (lf 3342681))) (node (node (node (lf 4764852231) (lf 819744752848519196) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 7822239236948668891180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 936845488912203788) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976937) (lf 1107999869354557520) (lf 7449976937) (lf 7449976937))) (node (node (lf 44532435656717) (lf 774702701744422928) (lf 44532435656717) (lf 44532435656717)) (node (lf 31339772796967) (lf 7896161325630509187124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 7305649324896429572116) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 1008922871206674448) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 138000521658388) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 936839987327189024) (lf 15101305037) (lf 15101305037)) (lf 3408175)) (node (node (lf 10773348927598900822020) (lf 9371954879332323426328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 17181925552) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 7305739405685070168100) (lf 15906676901) (lf 15906676901)) (lf 3211625))) (node (node (node (lf 1646727) (lf 1144008874291871788) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 9371900847131911159852) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407022094) (lf 9002947933666353479692) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13724904574675183108148) (lf 8707800052675719594040) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 918820090991050768) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9371900852629469298742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 8560226080294565445652) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075)) (node (node (lf 10330428900450345598996) (lf 6641602569237720039448) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592303) (lf 1130537656955863062) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1044936275599491104) (lf 17114587351) (lf 17114587351)) (lf 3375425)) (node (node (lf 10847144912192639614982) (lf 9371729701549977747484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 1130533262130511942) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8781541981979301953572) (lf 16040911047) (lf 16040911047)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 100066497314832) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9371810766343270563868) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 140754334629998) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 7674737338654227218470) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 12885450816) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 9371846805035894243374) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 1153011674090078222) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783927) (lf 8781587036667273412678) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190661) (lf 864790088797028368) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 112163608428616) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 891809493309505558) (lf 761931) (lf 761931)) (lf 3277077)) (node (node (lf 120958896808076) (lf 8264952076524132401176) (lf 120958896808076) (lf 120958896808076)) (node (lf 1441187619047669792) (lf 1130511269615927332) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925349) (lf 1107999865461932064) (lf 1925349) (lf 1925349)) (lf 3539277))) (node (node (node (lf 1220741) (lf 810737553325326360) (lf 1220741) (lf 1220741)) (node (lf 11068532865973856010252) (lf 7822203208151649861676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 936825693675978764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1040495) (lf 140750643134532) (lf 1040495) (lf 1040495))) (node (node (lf 1171471) (lf 14228676692) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 7822284277342989189172) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 96766955618324) (lf 5704818709) (lf 5704818709)) (node (lf 135256306679992) (lf 9076861061328427384936) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10256632912558071889926) (lf 12885426192) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558540946620442) (lf 139653010145376) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 828752495148040224) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 53328528744465) (lf 7896107267041817853976) (lf 53328528744465) (lf 53328528744465)) (node (lf 1663171) (lf 101166881374235) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8781397866791225835556) (lf 7852597349) (lf 7852597349)) (lf 3539291))) (node (node (node (lf 1171591) (lf 963856087936163868) (lf 1171591) (lf 1171591)) (node (lf 61026049810471) (lf 7527136367765052981292) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 7674674273965792755724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522370640) (lf 140753327489132) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1225023081257508878) (lf 864774695634010128) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667591) (lf 7674593213570546450452) (lf 7986667591) (lf 7986667591)) (lf 141304358887615)) (node (node (lf 14429905047) (lf 15033171984) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 1130517865612050452) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 101166881374240) (lf 14832738461) (lf 14832738461)) (lf 3375413)) (node (node (lf 15369347237) (lf 7084324429206577840156) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 1130531062167699512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 1153022670682914852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359083))) (node (node (node (lf 1646745) (lf 819754099167117364) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651750) (lf 9371954890327439704108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 663629) (lf 7674512145478718750734) (lf 663629) (lf 663629)) (node (lf 16443547829) (lf 1153035866164822072) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801155093) (lf 1144000075715018768) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 7822320312737077985344) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510272597) (lf 1153051256911921172) (lf 6510272597) (lf 6510272597)) (lf 3293443)) (node (node (lf 12416393365) (lf 7822194189957278826520) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 11812167712) (lf 8523341871) (lf 8523341871)) (node (lf 6510223393) (lf 1107986671322202144) (lf 6510223393) (lf 6510223393)) (lf 3506497)) (node (node (lf 15503646887) (lf 7822230220953321111580) (lf 15503646887) (lf 15503646887)) (node (lf 5436416071) (lf 140750776918086) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 8560226089090658467876) (lf 15503777959) (lf 15503777959)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 12416589991) (lf 7527091322972686172188) (lf 12416589991) (lf 12416589991)) (node (lf 7047028805) (lf 1130538760359821392) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 1153035864822644772) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 1144013272338382900) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 7527091332868290822190) (lf 11879702701) (lf 11879702701)) (node (lf 794705) (lf 6125057700878335901710) (lf 794705) (lf 794705)) (node (lf 69826975031351) (lf 9002902928456405270596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 83418980840614172431630340) (lf 954857684640038928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719541) (lf 9371864829330008408128) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839069209) (lf 1107967979624333334) (lf 5839069209) (lf 5839069209)) (lf 3547567)) (node (node (lf 18143888187405) (lf 7084333434206809341976) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 138001997414432) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 1071964470836232224) (lf 123709958095056) (lf 123709958095056)) (lf 3260741))) (node (node (node (lf 1597579) (lf 109964249595920) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 8265060165114212745244) (lf 15772000427) (lf 15772000427)) (node (lf 876619) (lf 6051198665889813790732) (lf 876619) (lf 876619)) (node (lf 130307900154029) (lf 936849889374634040) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 13423108168) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864357) (lf 116559910174766) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 1071953477867782158) (lf 1728595) (lf 1728595)) (node (lf 9372058511608756486326) (lf 9076843028238220197958) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136348821) (lf 1144013269854748688) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526425) (lf 139651399532616) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 8781478923887937257494) (lf 778267) (lf 778267)) (lf 3375389)) (node (node (lf 14899396750) (lf 7896026202248525037592) (lf 14899396750) (lf 14899396750)) (node (lf 9445602264933595545776) (lf 1130534359360454692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990887) (lf 1108015258624950304) (lf 1990887) (lf 1990887)) (lf 3539279))) (node (node (node (lf 13221601413) (lf 1008895936929988632) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 7527082324569524437036) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 140746883858444) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 1098987172541661254) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154239499) (lf 15033720928) (lf 3154239499) (lf 3154239499)) (node (lf 6936804533563976614036) (lf 7896107282434980642868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 1098959680723746836) (lf 134705007206597) (lf 134705007206597)) (lf 2089211)) (node (node (lf 100615582834835) (lf 1008916274136809488) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 1130531059214909452) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1071946878649925664) (lf 6510321749) (lf 6510321749)) (lf 3326247)) (node (node (lf 1351843) (lf 9371864807339775852568) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 138002669371472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1044931881579905060) (lf 7852564549) (lf 7852564549)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 7822338316140471222316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436399631) (lf 8560172032700990390284) (lf 5436399631) (lf 5436399631)) (node (lf 16443662515) (lf 7674728341350577111096) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 10200743952) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 1044931880506163220) (lf 135804116164807) (lf 135804116164807)) (lf 9408965512754617893054)) (node (node (lf 31338296188951) (lf 6641530511643681980440) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953559197) (lf 1130538756333289492) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 130853695766560) (lf 8523620447) (lf 8523620447)) (lf 3178809)) (node (node (lf 8412526040113556504708) (lf 94568469331996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 140754334187576) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 8781532974780047196196) (lf 7449927719) (lf 7449927719)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450149) (lf 9371765730346996776988) (lf 1450149) (lf 1450149)) (node (lf 13490512069) (lf 1130537662458789992) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 882802295128490022) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 1008906383028650038) (lf 13624270987) (lf 13624270987)) (node (lf 105564995961004) (lf 9371765740242601426990) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223437) (lf 7305649321597894688782) (lf 6510223437) (lf 6510223437)) (node (lf 13798700558169410289718) (lf 8781587035567761784900) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108257235091) (lf 864786790262095888) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 9371900858127027437632) (lf 12953526455) (lf 12953526455)) (node (lf 6510157849) (lf 7231862349700968775702) (lf 6510157849) (lf 6510157849)) (lf 3375377)) (node (node (lf 85837127663780156267462668) (lf 95667712540696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 138004682096672) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652176) (lf 1044943972181000224) (lf 140752589652176) (lf 140752589652176)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 548880) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8265096193911231774748) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 7674521151578461880332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1067481769849749676) (lf 1107986675215024184) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 954875276826345539) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 9371954891426951331886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 8560181040999756775438) (lf 14295916691) (lf 14295916691)) (node (lf 17249001657) (lf 8707908152260916215888) (lf 17249001657) (lf 17249001657))) (node (node (lf 7822230220957885309074) (lf 1008906378532012048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516157) (lf 123158993305676) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 8560181045397803286550) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 18143888220177) (lf 7527136356769936703512) (lf 18143888220177) (lf 18143888220177)) (node (lf 1153027620096901296) (lf 138000521805862) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 140753461166112) (lf 1925315) (lf 1925315)) (lf 3178841))) (node (node (node (lf 1105927) (lf 1144003925751349272) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 9371756731943835041836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 7674584201973245181964) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663150) (lf 1062963873080770640) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 18143082831885) (lf 17046683715) (lf 18143082831885) (lf 18143082831885)) (node (lf 9002857884217955877012) (lf 7822338320538517733428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 792723704303091732) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14093884496544902529118)) (node (node (lf 14429659287) (lf 1008918473160097808) (lf 14429659287) (lf 14429659287)) (node (lf 2056371) (lf 1130494775867523092) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 96768163627040) (lf 6241820701) (lf 6241820701)) (lf 3506477)) (node (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 138004682637422) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1107982276363206692) (lf 15638241477) (lf 15638241477)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 7896161321232462676012) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322848423588385046542) (lf 8560226075896518934540) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9224480056519836713138) (lf 7674737348549831868472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 819740897712504848) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 8560172037099036901396) (lf 122609976533143) (lf 122609976533143)) (lf 17248821441)) (node (node (lf 2214797333) (lf 8264843990133075312664) (lf 2214797333) (lf 2214797333)) (node (lf 864795044384964764) (lf 1130504671606538262) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 882806686598234144) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 10846928735012479320070) (lf 7527055294175667142684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035937878814244998) (lf 140754334285892) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 7674737337554715590692) (lf 16577798375) (lf 16577798375)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 107212584452112) (lf 1335429) (lf 1335429)) (node (lf 1908913) (lf 7896071240443822080028) (lf 1908913) (lf 1908913)) (node (lf 128107132035269) (lf 1130538762238869612) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1153022670817132582) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559941) (lf 1008911880586788928) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148170899) (lf 9371810776238875213870) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 8781388847497343172622) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 1153055658179723332) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 1008901980485435408) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515703) (lf 123158187999296) (lf 1515703) (lf 1515703)) (node (lf 1549291054011318296) (lf 9076536757075279380502) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3522833)) (node (node (lf 103364630315148) (lf 7379508360984463310872) (lf 103364630315148) (lf 103364630315148)) (node (lf 1441187619047702584) (lf 1130494776941264932) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1062963868517138464) (lf 942183) (lf 942183)) (lf 3375437))) (node (node (node (lf 4630683653) (lf 878296495538143256) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 123155772080156) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 96766418747404) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1044942877501489220) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 963886874261880899) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 8264961099116549947444) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 792716007721582612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248886969) (lf 1153051260938453072) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237015) (lf 918839882200645648) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 139652204838996) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 9076861016248450646038) (lf 1827027) (lf 1827027)) (lf 3227941)) (node (node (lf 53328528777233) (lf 105563317338136) (lf 53328528777233) (lf 53328528777233)) (node (lf 680003) (lf 1130531060959739942) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 6789149506826970382372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 864780749122306076) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 8264961094718503436332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1071953477733564428) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976913) (lf 140751448440912) (lf 7449976913) (lf 7449976913))) (node (node (lf 1224996691971784716) (lf 783709901133381648) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772698647) (lf 8265096207105371308084) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 7674584206371291693076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718)) (node (node (lf 14429642899) (lf 14227767312) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 1130504671472320532) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1071947978161569824) (lf 15101304989) (lf 15101304989)) (lf 3440943)) (node (node (lf 88255274414894044026257412) (lf 139648178307096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 1130511270958104632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 7674674287159932289060) (lf 16443547845) (lf 16443547845)) (lf 3260777))) (node (node (node (lf 1253509) (lf 864786796906020910) (lf 1253509) (lf 1253509)) (node (lf 131403384971407) (lf 8265105209906579554348) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879004368910) (lf 9076861010750892507148) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662549) (lf 8781587028970692018232) (lf 16443662549) (lf 16443662549))) (node (node (lf 29139004465171) (lf 954848888546885648) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 9002947938064399990804) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139)) (node (node (lf 10268893333) (lf 6715389545532692463640) (lf 10268893333) (lf 10268893333)) (node (lf 8523358271) (lf 140754333909014) (lf 8523358271) (lf 8523358271)) (node (lf 1827031) (lf 1062950674377408544) (lf 1827031) (lf 1827031)) (lf 3408193)) (node (node (lf 88859811120685952352403462) (lf 7084360458003596869660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1130534361642156102) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 9002902910864219226148) (lf 16040911015) (lf 16040911015)) (lf 3277175)))) (node (node (node (node (lf 1335431) (lf 105564055535632) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 7822320292945868685340) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 1130538762775740532) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742797) (lf 8560181054193896308774) (lf 7315742797) (lf 7315742797))) (node (node (lf 42334217805837) (lf 13087801408) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 112161863598126) (lf 16308920467) (lf 16308920467)) (node (lf 14027423944) (lf 828759097989333006) (lf 14027423944) (lf 14027423944)) (node (lf 16577781975) (lf 9076734941847163109446) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235077) (lf 900818886352863248) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 116561655005256) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 936845489583292438) (lf 1007709) (lf 1007709)) (lf 3162391)) (node (node (lf 990895282651824268) (lf 98966247473176) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1441187618913452064) (lf 1130512369127571492) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990885) (lf 140751447654432) (lf 1990885) (lf 1990885)) (lf 3359055))) (node (node (node (lf 1351813) (lf 819744752580083736) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 8264925065921484406828) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1044912086343483404) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 936857585956028486) (lf 8523735087) (lf 8523735087))) (node (node (lf 25839664226315) (lf 14362632278) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025301) (lf 8265006135112823734324) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433429) (lf 828743699054985236) (lf 7852433429) (lf 7852433429)) (node (lf 140753999036600) (lf 9076870070726705397868) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10256777027746147745798) (lf 1144019866924613648) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564861) (lf 137998104789004) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 882795691481792544) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728707) (lf 101166881923128) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 828759099465728036) (lf 7047258181) (lf 7047258181)) (lf 3318163))) (node (node (node (lf 1237127) (lf 1008895937198424092) (lf 1237127) (lf 1237127)) (node (lf 61026049777679) (lf 7822284272944942678060) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 8560117989505461846028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522337872) (lf 140753461706862) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1225023081257508876) (lf 900803493189845008) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 93694038668630720082395158) (lf 123157382692916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839052823) (lf 828759098391986196) (lf 5839052823) (lf 5839052823)) (lf 140204310388959)) (node (node (lf 7896026202252887867526) (lf 1144037459110920208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 1130531059751780372) (lf 4094074909) (lf 4094074909)) (node (lf 1008927826794610844) (lf 108863462883360) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3391797)) (node (node (lf 12148056197) (lf 7379472334386467536924) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1130533261190987832) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7305793448880598712356) (lf 1892455) (lf 1892455)) (lf 3244397))) (node (node (node (lf 109961364422788) (lf 864790095440904244) (lf 109961364422788) (lf 109961364422788)) (node (lf 8781442908838841073806) (lf 139649520484396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448785) (lf 6051207674188580175886) (lf 5436448785) (lf 5436448785)) (node (lf 16443416757) (lf 1153049060304551992) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004465157) (lf 810742494416699408) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839167561) (lf 1153055654958497812) (lf 5839167561) (lf 5839167561)) (lf 3350935)) (node (node (lf 101165338640532) (lf 8264916047727113371672) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575607) (lf 16845766688) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600452128) (lf 140749836845088) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522881)) (node (node (lf 100617059360903) (lf 8264952078723155656732) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 140754334302278) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 8707800041680603316260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 1450151) (lf 7822239228152575868956) (lf 1450151) (lf 1450151)) (node (lf 7047094345) (lf 140754334384208) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 8781695104366632828964) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 864791194952532022) (lf 11476770955) (lf 11476770955)) (node (lf 106114751783085) (lf 7822239238048180518958) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223377) (lf 792723703900438542) (lf 6510223377) (lf 6510223377)) (node (lf 65427854778423) (lf 1153030369411907652) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 83418980840616371656237060) (lf 1008900880973791248) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416639157) (lf 7896161332227578953792) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 6125057705276382412822) (lf 6510256201) (lf 6510256201)) (lf 3195149)) (node (node (lf 85835946946058649289785356) (lf 7822203197156533583896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 138002668584992) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 1098986069003108384) (lf 140752589668572) (lf 140752589668572)) (lf 3293509))) (node (node (node (lf 1335443) (lf 116553870237712) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 7674512144379207122956) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 1062950678941237304) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 13422362691) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 9371900848231422787630) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 1098975075632054286) (lf 5839167571) (lf 5839167571)) (node (lf 17249001717) (lf 1153049061244076102) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283269) (lf 864791188308672528) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581241) (lf 116561923440716) (lf 1581241) (lf 1581241)) (node (lf 680011) (lf 7305793441184017317910) (lf 680011) (lf 680011)) (lf 3391773)) (node (node (lf 14899724438) (lf 8264961083723387158552) (lf 14899724438) (lf 14899724438)) (node (lf 1153027620231151800) (lf 1130537657895387172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 140753326932000) (lf 1892547) (lf 1892547)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (node (lf 130304812916909) (lf 7822230229749414133804) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871693) (lf 792723703766220812) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017663206) (lf 1107994371796418630) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745222795) (lf 15033172035) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 8265042163909842763828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 1107966880112705556) (lf 121510330671253) (lf 121510330671253)) (lf 2056435)) (node (node (lf 118207768879251) (lf 13422362640) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 1130493675953225742) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1098968476816801824) (lf 6510321741) (lf 6510321741)) (lf 3375405)) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 138004279984232) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1062946280089419812) (lf 7852564517) (lf 7852564517)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 783720904101576748) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 8265060173910305767468) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747471) (lf 7674737324360576057356) (lf 7449747471) (lf 7449747471)) (node (lf 16577880275) (lf 8560172056890246201400) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 1143997876691730448) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 9371810780636921724982) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1107982275289464852) (lf 118211661586583) (lf 118211661586583)) (lf 17249067233)) (node (node (lf 2214797335) (lf 7084252369413516525592) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 140754333892628) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 134152230699040) (lf 778327) (lf 778327)) (lf 3211577)) (node (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 1130512371275055172) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 9002893903664964468772) (lf 7986798663) (lf 7986798663)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 83565232717840) (lf 1106053) (lf 1106053)) (node (lf 1515685) (lf 7379562406379015110684) (lf 1515685) (lf 1515685)) (node (lf 128107132035271) (lf 1130538761970434152) (lf 128107132035271) (lf 128107132035271)) (node (lf 109412288176133265261412394) (lf 891809494383247398) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 909820592747806859) (lf 12215148598) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 7674584203072756809742) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798732086115580952630) (lf 1153035866970128452) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99516339626131) (lf 900815587817930768) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719513) (lf 8265105220901695832128) (lf 106115288719513) (lf 106115288719513)) (node (lf 1549291054145634328) (lf 7305649325995941199894) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3408145)) (node (node (lf 103914386137229) (lf 9371729699350954491928) (lf 103914386137229) (lf 103914386137229)) (node (lf 2089151) (lf 138005084799008) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 1071965570347876384) (lf 843877) (lf 843877)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 1597456) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 116558702215196) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8781325796003048243212) (lf 1679437) (lf 1679437)) (node (lf 130307833036972) (lf 140749837828152) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 112711552966797) (lf 13691543628) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 139649654702126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9076734911060837531662) (lf 16309215443) (lf 16309215443)) (node (lf 16577798329) (lf 8781713142954398154832) (lf 16577798329) (lf 16577798329))) (node (node (lf 7822230218758660702340) (lf 12214255632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499755) (lf 139651667968076) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1153030366324899862) (lf 1810643) (lf 1810643)) (lf 3522845)) (node (node (lf 35736342732825) (lf 7822284261949826400280) (lf 35736342732825) (lf 35736342732825)) (node (lf 565315) (lf 1130504672680280102) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1108019656671526944) (lf 1925283) (lf 1925283)) (lf 3211609))) (node (node (node (lf 1543626759) (lf 1144021517937393688) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 7084369473998944649260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7674593209172499939340) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630382) (lf 1071971072335528016) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 44531361898509) (lf 17047249022) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 990909030104334484) (lf 6789140490831622602772) (lf 990909030104334484) (lf 990909030104334484)) (lf 14093884496544902529086)) (node (node (lf 118207768879239) (lf 13690830864) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056363) (lf 96766955577364) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 828753594659684384) (lf 6241755165) (lf 6241755165)) (lf 3522861)) (node (node (lf 10773348927599370608674) (lf 9371909843336049639448) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111478853765) (lf 138005085290612) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 140749300858916) (lf 16443613413) (lf 16443613413)) (lf 3309923))) (node (node (node (lf 1253511) (lf 11543273516) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 8265096202707324796972) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182422974478) (lf 8707800028486463782924) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 2007157) (lf 8560181064089500958776) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 864776894657298448) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 9371864823832450269238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 7674737328758622568468) (lf 135804116066455) (lf 135804116066455)) (lf 141304291655872)) (node (node (lf 3825410069) (lf 85772107743256) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 1130531059885998102) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 891813885987192864) (lf 17114603743) (lf 17114603743)) (lf 3522875)) (node (node (lf 10847144912193109418018) (lf 7822203199355556839452) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 1130517868967493702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 8560181053094384680996) (lf 15638257863) (lf 15638257863)) (lf 3162487)))) (node (node (node (node (lf 1597573) (lf 89620666875920) (lf 1597573) (lf 1597573)) (node (lf 1908921) (lf 8265006121918684200988) (lf 1908921) (lf 1908921)) (node (lf 14027399365) (lf 140754334613612) (lf 14027399365) (lf 14027399365)) (node (lf 16040943787) (lf 7305793449980110340134) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 1008913531800387648) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936883) (lf 7896107279136445759534) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 9002749776382260445198) (lf 6510223377) (lf 6510223377)) (node (lf 17114783975) (lf 8560226107782356140102) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339658901) (lf 11677319184) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639129) (lf 9371954901322555981888) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 792724803948953622) (lf 778333) (lf 778333)) (lf 3490067)) (node (node (lf 120956816359564) (lf 7527082313574408159256) (lf 120956816359564) (lf 120956816359564)) (node (lf 11806208975238779568160) (lf 138000521789476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 1071971067906097184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 783715955561054232) (lf 4630814725) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 139648446742556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 828739301008474124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909419) (lf 1098986073030033476) (lf 909419) (lf 909419))) (node (node (lf 918828892453707914) (lf 14228414548) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573461) (lf 100067638165556) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 738671705165398036) (lf 1744981) (lf 1744981)) (node (lf 140753999134952) (lf 1153052360450097232) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 47832447000599) (lf 954868679756480528) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 123159664394326) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 747687700647411744) (lf 1827019) (lf 1827019)) (lf 3260709)) (node (node (lf 53330676293661) (lf 9371810764144247308312) (lf 53330676293661) (lf 53330676293661)) (node (lf 1614019) (lf 1130538757541249062) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 7305658340891777351716) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 4764917767) (lf 918820090991370268) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1107982274752593932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 140753059053672) (lf 7449944145) (lf 7449944145))) (node (node (lf 1225023080250851340) (lf 810731499300257808) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424767508519) (lf 116560312827956) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 8560027921910960783380) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304358953199)) (node (node (lf 12282159239) (lf 1144030862041055248) (lf 12282159239) (lf 12282159239)) (node (lf 4362575917) (lf 1130511268542185492) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1107976775717404704) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 12148121765) (lf 6641602571436743295004) (lf 12148121765) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 1130512370469748792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8560118002699601379364) (lf 16443547813) (lf 16443547813)) (lf 3309929))) (node (node (node (lf 13490135173) (lf 11678277678) (lf 13490135173) (lf 13490135173)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 6051198666989325418510) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 9002947957855609290808) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004497941) (lf 1008892084880637968) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 1153035863748902932) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847)) (node (node (lf 101715094462613) (lf 7084324427007554584600) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 137999715434528) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 1071957873766367264) (lf 2089183) (lf 2089183)) (lf 3440961)) (node (node (lf 12282355879) (lf 7379508363183486566428) (lf 12282355879) (lf 12282355879)) (node (lf 4899528773) (lf 1130537660177088582) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 9076689887159191650340) (lf 16577781959) (lf 16577781959)) (lf 3342711)))) (node (node (node (node (lf 1597575) (lf 105557613084688) (lf 1597575) (lf 1597575)) (node (lf 7181033515) (lf 109961632350236) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 6051171644292049518604) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 9076861025044543668262) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 1144019869408149568) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 9371864819434403758126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15034097868) (lf 882802293517877262) (lf 15034097868) (lf 15034097868)) (node (lf 16577781943) (lf 1153035867104346182) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 954862082686615568) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 117661166649416) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 1107982275423682582) (lf 761883) (lf 761883)) (lf 3277079)) (node (node (lf 12819030159) (lf 9371756720948718764056) (lf 12819030159) (lf 12819030159)) (node (lf 141300197728433) (lf 1130517866685792292) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876163) (lf 1071984262045827104) (lf 1876163) (lf 1876163)) (lf 3408207))) (node (node (node (lf 1613957) (lf 864780748853870616) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 95669054717996) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 1062926485121400844) (lf 130306155323595) (lf 130306155323595)) (node (lf 909359) (lf 1044943977013116998) (lf 909359) (lf 909359))) (node (node (lf 25839664226311) (lf 14362001475) (lf 25839664226311) (lf 25839664226311)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 882786895388737556) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753864818872) (lf 9076897092324469669996) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84023517546404981246148614) (lf 918844280247222288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 1130493675819008012) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 891802890870751264) (lf 2056395) (lf 2056395)) (lf 3211559)) (node (node (lf 53330676293649) (lf 7822338305145354944536) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926681115943860034904130) (lf 138001058758712) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 882802294994272292) (lf 7047258149) (lf 7047258149)) (lf 3375457))) (node (node (node (lf 1368199) (lf 1008913529384468508) (lf 1368199) (lf 1368199)) (node (lf 11142112669538808283150) (lf 105564659515436) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 8707691942095406694412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 140753864360052) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 918817891967762448) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 882802293920530452) (lf 7986667543) (lf 7986667543)) (lf 140204310388927)) (node (node (lf 1253401) (lf 17046683664) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 1130533258775068692) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 114361021104160) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 15369412773) (lf 7527046286976412385308) (lf 15369412773) (lf 15369412773)) (node (lf 5839069255) (lf 1130534360702631992) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 7674728330355460833316) (lf 7986815079) (lf 7986815079)) (lf 3285391))) (node (node (node (lf 1138699) (lf 900818892459933748) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 8264952088618760306734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 738668406630514702) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 9076861034940148318264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801187861) (lf 864785690750451728) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405154423445291032) (lf 9371846814931498893376) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839167513) (lf 891795194289324054) (lf 5839167513) (lf 5839167513)) (lf 3449251)) (node (node (lf 237595) (lf 94568200896536) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 101158828113947) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 891820483057057824) (lf 141302345490641) (lf 141302345490641)) (lf 3547567)) (node (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 1130531063778312272) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 8781587017975575740452) (lf 1908841) (lf 1908841)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 1515687) (lf 8264961085922410414108) (lf 1515687) (lf 1515687)) (node (lf 114912455614661) (lf 1130533264412213352) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 9076861023945032040484) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 864791188510081078) (lf 13624254603) (lf 13624254603)) (node (lf 12953460911) (lf 8264961095818015064110) (lf 12953460911) (lf 12953460911)) (node (lf 663569) (lf 6789140487533087719438) (lf 663569) (lf 663569)) (node (lf 13798732086116386390102) (lf 8560226106682844512324) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 86321931657363) (lf 11543085072) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107974297) (lf 8265096213702441074752) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256153) (lf 792723704437309462) (lf 6510256153) (lf 6510256153)) (lf 3244301)) (node (node (lf 85837127663781805736280084) (lf 7895990173451506008088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 138004279394336) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1107993268392067104) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342661))) (node (node (node (lf 1597587) (lf 123156241842192) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 9371864809538799108124) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 8707529812508821061644) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 1071957878195994680) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 7305793436785970806798) (lf 14430150867) (lf 14430150867)) (node (lf 16577896681) (lf 9076861042636729712710) (lf 16577896681) (lf 16577896681))) (node (node (lf 6641530511650192507012) (lf 900819985864507408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 9371900864724097204300) (lf 12953526425) (lf 12953526425)) (node (lf 614427) (lf 8560172038198548529174) (lf 614427) (lf 614427)) (lf 3440925)) (node (node (lf 14899724430) (lf 100065759117336) (lf 14899724430) (lf 14899724430)) (node (lf 1153027620231151792) (lf 1130538757407031332) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 1099009158747635744) (lf 1892515) (lf 1892515)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 8264952087519248678956) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 7231862344203410636812) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 140750777352262) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 109963242962996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 140747420729364) (lf 134705007206549) (lf 134705007206549)) (lf 2056427)) (node (node (lf 10268893319) (lf 1144024264971190288) (lf 10268893319) (lf 10268893319)) (node (lf 2056383) (lf 138000521609230) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1107975676205760544) (lf 6510321693) (lf 6510321693)) (lf 3391789)) (node (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 138004548419692) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1071953479344177188) (lf 6778560549) (lf 6778560549)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 819749701120606252) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 112161729380396) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449665551) (lf 8560181039900245147660) (lf 7449665551) (lf 7449665551)) (node (lf 16577880243) (lf 8781532985775163473976) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 774704900767711248) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 109963377180726) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 7674674278363839266836) (lf 135804116164759) (lf 135804116164759)) (lf 17249067201)) (node (node (lf 3825410071) (lf 7379400274593406222360) (lf 3825410071) (lf 3825410071)) (node (lf 12685058205) (lf 1130493676490096662) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 135251742343200) (lf 8523604055) (lf 8523604055)) (lf 3277113)) (node (node (lf 30239724199943) (lf 6715398554930970476572) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575462789314) (lf 1130531062973005892) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 9076680879959936892964) (lf 7986798631) (lf 7986798631)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 89620398407696) (lf 1138821) (lf 1138821)) (node (lf 1908901) (lf 7527136358968959959068) (lf 1908901) (lf 1908901)) (node (lf 14027399367) (lf 140754334580840) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 1107982276497424422) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 1144014371850010678) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8265006131814288850990) (lf 3691421747) (lf 3691421747)) (node (lf 5436448785) (lf 8560027918612425900046) (lf 5436448785) (lf 5436448785)) (node (lf 17114783987) (lf 1153049061109858372) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670547) (lf 918829986595848208) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 1549285556453179416) (lf 7674584207470803320854) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3457297)) (node (node (lf 121508719730837) (lf 6715425574329711493144) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 17180131355) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1107994367903711264) (lf 942181) (lf 942181)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 139646432993296) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 9371900838335818137628) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 738667307118886924) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 891820490170613828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774704907278172292) (lf 13690830915) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740197) (lf 7379517383576880857140) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 9076861011850404134926) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 9003074071839315427408) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957683957892) (lf 1144014369366392848) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516139) (lf 117661971955796) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1153035863883120662) (lf 1810635) (lf 1810635)) (lf 3178789)) (node (node (lf 53328528777241) (lf 7896071238244798824472) (lf 53328528777241) (lf 53328528777241)) (node (lf 581699) (lf 1130511269750145062) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 140753998102560) (lf 1990851) (lf 1990851)) (lf 3277145))) (node (node (node (lf 2617368583) (lf 810737553593761820) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 7527091331768779194412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 891809492638416908) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 1098992670099800144) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44532435656719) (lf 702645106632753168) (lf 44532435656719) (lf 44532435656719)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 7231862348601457147924) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544902398014)) (node (node (lf 118209782161559) (lf 1144026463994478608) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126004373065187498) (lf 96766956363796) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305045) (lf 882796790993436704) (lf 15101305045) (lf 15101305045)) (lf 3359023)) (node (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 138005219508342) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 7231952429390097743908) (lf 15906676933) (lf 15906676933)) (lf 3178857))) (node (node (node (lf 13490135175) (lf 13087637548) (lf 13490135175) (lf 13490135175)) (node (lf 131404458762415) (lf 116559775957036) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920488879407054862) (lf 8781587004781436207116) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1675403390463279188) (lf 8560226100085774745656) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 945853788350218387) (lf 900805692213133328) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 8560181044298291658772) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162371)) (node (node (lf 3825475609) (lf 9371648634557661675544) (lf 3825475609) (lf 3825475609)) (node (lf 4362592311) (lf 1130533258909286422) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 936849882931986464) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 10847144907794593103878) (lf 95667980976156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 1130531063107223622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 8707755005684329529380) (lf 16577847527) (lf 16577847527)) (lf 3211639)))) (node (node (node (node (lf 1138823) (lf 98966985670672) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230564) (lf 105563585773596) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15638012101) (lf 1130538762373087342) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 1153029267886997542) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388627) (lf 109962840309806) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 9076536752677232869390) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783959) (lf 8707800060372300988486) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525703317) (lf 1144009971319816208) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 139650862661696) (lf 12953526453) (lf 12953526453)) (node (lf 761939) (lf 828759098526203926) (lf 761939) (lf 761939)) (lf 3195157)) (node (node (lf 120958896808084) (lf 7822230218754297856024) (lf 120958896808084) (lf 120958896808084)) (node (lf 1441187619047702560) (lf 1130504672546062372) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892581) (lf 1098992666072973344) (lf 1892581) (lf 1892581)) (lf 3457357))) (node (node (node (lf 1155205) (lf 878297595049787416) (lf 1155205) (lf 1155205)) (node (lf 11068532865973856059404) (lf 6715398563727063498796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 882782497342226444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960495) (lf 1107993272284790852) (lf 7449960495) (lf 7449960495))) (node (node (lf 918828892453707908) (lf 14227767363) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447589) (lf 7527136372163099492404) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 747678904554356756) (lf 7852433477) (lf 7852433477)) (node (lf 140753999134904) (lf 1153055658985029712) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 47832446984211) (lf 1008911876090232848) (lf 47832446984211) (lf 47832446984211)) (node (lf 352283) (lf 139652339056726) (lf 352283) (lf 352283)) (node (lf 2056415) (lf 96768029392928) (lf 2056415) (lf 2056415)) (lf 3309861)) (node (node (lf 35736342700049) (lf 7822320290746845429784) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630403) (lf 140754334040102) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 7674593222366639472676) (lf 7315726437) (lf 7315726437)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 954848888547205148) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 9371765739143089799212) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 140749300662284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315726417) (lf 1108015262517346412) (lf 7315726417) (lf 7315726417))) (node (node (lf 10035389081661512728588) (lf 819738698689216528) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424767508503) (lf 9371900851529957670964) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9076536755975767752724) (lf 1761367) (lf 1761367)) (lf 141304358887647)) (node (node (lf 14429642887) (lf 14362001424) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 1130512368053829652) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 140748628738080) (lf 14832803997) (lf 14832803997)) (lf 3522863)) (node (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 1130517868027969592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9076626836764408348708) (lf 15369543845) (lf 15369543845)) (lf 3342697))) (node (node (node (lf 1646725) (lf 13087653934) (lf 1646725) (lf 1646725)) (node (lf 7010555477762724118670) (lf 123156845821996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 792714907807285262) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 9076734934150581715000) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190542357) (lf 10469212176) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 139650191573046) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 9076861015148939018260) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3285391)) (node (node (lf 12416393367) (lf 7527046284777389129752) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 137999849668640) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1098979471933243424) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 15503581351) (lf 7527082315773431414812) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 1130538759688732742) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1153030367264423972) (lf 16577781927) (lf 16577781927)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 109962102112272) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 9371846795140289593372) (lf 11745468587) (lf 11745468587)) (node (lf 630859) (lf 792711609138135052) (lf 630859) (lf 630859)) (node (lf 7315497005) (lf 882806693846089784) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136196747268) (lf 1144019866924638272) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1482805) (lf 7896161322331974303790) (lf 1482805) (lf 1482805)) (node (lf 15034097864) (lf 936845489046421518) (lf 15034097864) (lf 15034097864)) (node (lf 16577650871) (lf 8781695123058330501190) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 1008905279020367888) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515701) (lf 9371909869724328706120) (lf 1515701) (lf 1515701)) (node (lf 778315) (lf 140749300744214) (lf 778315) (lf 778315)) (lf 3326231)) (node (node (lf 14966513807) (lf 7084369463003828371480) (lf 14966513807) (lf 14966513807)) (node (lf 141300197695665) (lf 1130531060825522212) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876131) (lf 1108013059601661984) (lf 1876131) (lf 1876131)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 900803493190197272) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 9371729710346070769708) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 1071933684510359564) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 1062958375522631750) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973575) (lf 14362894422) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 9371810779537410097204) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 936830091722489876) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 1153056760375722092) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238889312262) (lf 954873077803057168) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1548459) (lf 1130504670935449612) (lf 1548459) (lf 1548459)) (node (lf 1126021967398977738) (lf 936838887815544864) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3260711)) (node (node (lf 303139) (lf 8265060162915189489688) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 138001864065092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 891809494249029668) (lf 7852630117) (lf 7852630117)) (lf 3408225))) (node (node (node (lf 1630343) (lf 10940022812) (lf 1630343) (lf 1630343)) (node (lf 11142328850567594852390) (lf 9371810775139363586092) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 1153022669072302092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 140753998577782) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 954846689523597328) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 7527136373262611120182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 891809493175287828) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099733975230)) (node (node (lf 31337759301653) (lf 6346382606463792283672) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 1130534358286712852) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 127555160834080) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 99517413499013) (lf 7822194192156302082076) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912925767) (lf 1130537659237564472) (lf 6912925767) (lf 6912925767)) (node (lf 7047274567) (lf 8560172045895129923620) (lf 7047274567) (lf 7047274567)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 1008905283517022260) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715618958) (lf 98967723868206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663625) (lf 828740400520101902) (lf 663625) (lf 663625)) (node (lf 2023543) (lf 7674737355146901635140) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 900814488306286608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1405158271937331224) (lf 8265060184905422045248) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510272585) (lf 936831191234117654) (lf 6510272585) (lf 6510272585)) (lf 3482023)) (node (node (lf 221203) (lf 9371720692151699734552) (lf 221203) (lf 221203)) (node (lf 1581247) (lf 101163324604448) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 936856480001851424) (lf 141302345474257) (lf 141302345474257)) (lf 3178821)) (node (node (lf 8486322024707295297670) (lf 9371756723147742019612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 1071971067906097179) (lf 5436416069) (lf 5436416069)) (node (lf 7047274569) (lf 9002947946860493013028) (lf 7047274569) (lf 7047274569)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p28625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c1da807100ee01e437a8ed306d2162c7f58f7d07b2175c7f68077076a01e437a8ed300e2105c205858b1fd60f642eb8f7d0a560da40508fff04960d1410f8ff69fff0ed403c900700e201dc37a80a10052105c205858b1da63fac1ec85970b3614ac1b48ffd050603240d381a3070a0e340a9900c8b171bd41b48ed31ffa401c1da8199032e02840148fff021e038c07383d90b2e162c0d284f1070a0e34806458b8dea0da40cb90070332028401480e30b160d1410f8fda8b171bd42b98575200e162c1c2900d8d461bb435a5009876a4022805c37f074140262a7855107b1401e80381bd037220f2803c893108706dc4214fdb819206822c5c369033202840cb80291fb6038c1a78537034916262c5852b0b111db640583390efa1db2802c57309dd400e16e9001900a1d863fb87609fff0ed42cd84b107b2155c08784ce9ffb0ed42e983d90aae13240cb4ffb8aae065a7fcc6e50c893fde06481a69feb26bc0de89c89fe73fbc7f881bd139d3fc64d5848d13613fbe0dc81b716253fb62958251068a3f640d280e303253fae2ab854f0de93fa619283a09fcf3f9437ac6f5037a06e40d989649fcb15bc2c14fe39fc6285c0d589b29fc706dc0d8896c9fc3032c6284fdf810602c27eec4a90cd51fa63fd87e8983f033c0688c1e9fb702840cb80e500513f660e3822100513f5e16a81f09fab0df41d04fd384aa19227e8c3af00ae0f823f5c7350fba1faa7e7c291069d3f360e285f30b651b5e36b864a9f9719343e74bdf843e09da5b0cbdf05422d827e4c03d07ad3f1e2d986c50cca14fa7e2c00b0e5e1fe43774fc386721dc440087689f830dc41c943bf875a0efa7dfc7f90f113ef60df81ce9f77016c03d46618d8a19827dcc3ad0b7610041df4fb782d612e44e246618cc214fa7dac2a10b7a00c40e84fb38b76100c3004fb185fa1cec3fc87629f5f038c0944fad834a0e341c4864a9f57052c2b981a89f5315d41c686e0816b02d400780b69de30e147784fa78aaa0f1422b4fa587021b0c34786e70dbd3e8e2bd8fa1872e3e7e3e187c50ef13ad62b686c30dd228561c086e08deb1bd44b581b113611bd60d581b714290eae24181318c723ad2095c12b002204c21d4c3ab06760ea2379c00b0dea1bca7cec61308553e6e043843f01651fb603487ec9f3315ec3688f979dc21ef278ec2851e393cce0ad808303411c863fb8720801300240008f328fdb0edc27685f507dd1bde1c586e28de316f40e744c3897a130c29f468b8ec61d9c37886f70fda1f4c2c7c68b0b1e18027b2c00900023d927cac67b0d713e4e14882ea9f233dbc3b24f8f8ff21f3a38bc6f70f5e143a003c00700021c5c17e4f8d81c6056a7c5c3551dad1b8e36186e29f131f4c7c3c7dd0ecd101e2038f589f0b14442bb849c9f07129c29f471782061c5c3b24f81896a143a7bfc4091ed93df62e7844f07b13dee224849a9ef33dd430047178ff61c5a7bbc4e50a7d3dd67b787d09ee7175c02483d49ee31eec3c24f6f8ff61cc2206c40d1edb17b47ac4f6b81ca0d3a7b4c045058204b239cc7d7039e1bee37d87389ecf02340144f658b76180479783c09e67143c79983c09ec71f743d74f618a7e0d040cd4f5f876e0fa27acc3b707d53bae1db8f588f3f3bac3cf4f5d8c1e19127adc6c303fe17cc2fb86e29eb317e41f54f57838a07fa720c6511c813d5624b85829ea7154c7684f51843e0a0c13e4f4f86d20e6a7a6c121021e00a27a5c10b023600a21cdc55707353d262aa84cc9e8f17d47a2c3b707dd3d0e1db85f907dd3d060e285f903fd3cfe2a8849708ad1fc637286e716251c1e3f887068f3720043cd47198fba1c623edc7f10fb53cf62a884569e771fec3c047a78e4a1efa37fc6ff0f3d1d1e3fe87468dfb1bf43d34f398ab23cde1b181989e6b1e143dd87369e671e043fd87ac9da715647694f31801200042dd83bf0c023cbe3c087fb0fa13cb630786289e570a1c78d4f239e4619623ffc5ef0c891d6615687ff10021d62794c21f04f1076610f862503b2092a793c5a30b521912792c5970b321912791c7ff10021f7a790c12507a213523f0c6ff0fc13c7e35f85690c721b2a78ec36107413c6e19183a09e330c6476c4f178152066278ac1c703920d3a789c0e900513c4610f824e9e1f02e40d34ed78d7e18e476b4f0d884e14fa779c36f1de53c2e3b987258ffa1c92388c77901ae1c063808710889b0d9410f828303aa3c24226824a9e1307541b282489e0f0d545304f05818e069a781c0eb03493c063b9875b8ffa1d6a77fc3b9077614fa77ec0ab03be094277dc2911df3087c1b2834e9dbb145476e4ef786ce04540cb4ef5833206541b3812c9de70a3c16e4ef182920692777c5d307ad3bb6397864d8ff21cea325c64b0b4219323bdc80b07261c0e381877a8eaf1c0c3ab47c98de21f242ca4ee79dce1b42775c7e3100d3ba61318ee7900e1d563f187548e9f20043a74ee581c600a2771c4a7099d3b8640087fe9dbf0e8419e82ea9dbb14642374edb862e3b661af83a09daf0dcc2b486d1072e3b563ff88010ee13b4e0568ed186d20662767c37106ae05f41cb80950ef20624395c7010e553b360be809503123b2e06b8ec98e4a1ff43864ec789063b162b0857a8737045c0cb439987360cac1cc4ec382fa151c1ab81b5030d3b0617c836f0731) (ReplayFast.packedGroup 6 0xa40c7808d0a6a069a0c7c19f031d1cc637a83b5032a155c2ac8f7d07b216d47f98c1f18561cc44cb8aff0c01265e6fc8e6f1d5633c4150823112e1110e2ef860083231bd41b3900706820cec1da818d0322265c22181a6932f0fc429985730aea067c4cb848718563fd46148c7719a633c466c8ced18f206fc2de85df00ae31ac3004c7798ee266415282a1193f380c3528dfe98ef06f427c8991135a0a842678c5b8d4a380a614cc2b19ce374c61481bd09f239e44d686a5099d30a64cc82a71cea1a9473c499f8436098a4cbc6ed0d750f1e05b833f0676162c2058415076a01c403b8079193e3c4c37a83671fb615cc2ba8c29033e31dc4cf818d078e028c4cb4c298ae6401c37a833b0342326c61480d11c76316c68d4c299852316c6274c9b867a06347f04c7780ee162c64f807900e2105420b80b71e26401c37a8367189a3f6c2ba8573067e0cec0cf89bf133e3ccc0c683c6989b175c0f14997932e32924dfc2e705c6085a4cbc0cf189a31dc0b589be878f01e4803840b082e10541da807100ee00a40598151078a0f1c0f189970cfa197c8178277040e32940678c59193532966708e3b1ca205ac26c8ff4932f32946708e4f1b8212ec0b582a7132d32960678ca5190a31dc7f782a70af226627f0c533033e020c07780289fb71bd41b3900706820cec1da81a5034e063c7ed81910887020c01480b308863c0a7edc6f5076a06542ab85591efa0f642e985d71fe631446708e4f1c96370425d82a71f1308c4522418f876a038c0c7808b0051063e1b38341031e04b425fc4bf0a7d3c4e1b18f1312da06cc4e74f13835606e45194ee7810602ba690c33b067a3f942b785530a9e40240d2836b0ba6175c7d782c8993f105c20a8077193d32b619d84518ade069a05bc417082a01dc05b8451193f16241da8fe50a9e40247be85970b323fe464f4ca38aa23f9264fc4872029312e04c8c6c83ff0e141c481fe88a3105405b858b00e201dc03c8fff08a22c562a98fe48e730e0c1744451876a3f9c29585312012167c1458389034e069413380c51e260d3a1d5c5cf08a618c205bc58b0816105c20a83b500e201dc03c83ab0422082c102873908a202dc05786f5078e110c229802101060214143837f0342069c29b85730aea0d3c80d864b05ca0a6430b85fb0b65114639c83b5162a0a1c1c49007203e312c1da808304ce02cc014834f08a203940cb4b158e7240a458a4c6b8f9e1fe439d80c103dd31967358d2118b7136c0b28ff498b305bc2bc8999134a0bd44d84c4d837a06e424689aa9897069c80f852b204d2c56145837f034e14ac29b902693c3098c35f8ee68e730fc439c86f5050e121c4f08c1f162a30ae0b7816b19cd2c5658a8c25836625b260fcc4b18d6316461281bf0b7a2bfc7bc8fb493c31bd41bf838f07e2307c1e284c913c2312c6358c7118b216f457f82a302de18047c48300983f04a47d7801f1fb5278660f81ab0372278404c8a22983f2c540d9895f013225a258ac96b012a25ea39cc3b5032606642ab85591efa0f642da873901a22c5460f865718b9307e2bc816f137f11ec4df4b1598b605bc2bc89ce8e732c5463587391cdd2c5657f86010f9e1fe439d87890e62312c6328c59189a06fc1d7805703e20f8416782d309ae3e3461547318e621ce47384aff8bbe178470c47318fa21fec39881cf0e72374a0e7c1bf005a08c40e7473982de25f404c89c08757102c20b8415076a01dc03c83f107562bfc58a81990aae15647be83d90b6a175c39c4aff95fe2c5680886f495ff06642ac8193033214ac2ab8ff306fe3b6c0d28a8f81c604b239ccc511c96392471d8dc10bbe18040df8231005a1ce24cfcc1f1fc2327a1d5c58b0816105c20a807100ee01e4812837f076a401c1c2838d0712267c296852b1fd611441ec80b30bae007c04181a302b613bc81683aa933f0e241c68385200e1bd41a38343032e40c400f80a30106021c7fe9033079612fc091853f03c615cc80383ab205a267c65681b7161a2c545708a8f19462bfa656cff5134a27444c489bf19471a0c23d80c11959267e0de81b91fea3fc44da899f0d0639421d5c64b19460eac81181b70c7a2a3a819c3b507b204b42eb831f058940c68038347076a02cc01483c50886039c29f8573206140be803867d0b4616a40ff864f042e1ac41d5902f204540c681881bd03723fd427c89aca063273c817c1b7161a13f4583502da01a1aac10b502981060322812c58b082e1054038807700f240947f486f5200e40a42958451034e40ae04180b2a0530ed480f8fe9204e020c059802908863c0c2ba86eca04f06840d385731e2a0ed40cb80e30052056c051808506263ff41a782e50d7140961da83a70dea401c81281a1034e14ac2b9819701c600a40ad80a306263ff435e5025876a0e9c37a9007203e020c0598029088611440cb8f0301ca15d41a780c904e60eac7f7902393a2408631c8e5aa03f14c429b8197034a40760d380e3010600a21d5c1bd03720eac4da501b815e3cce00f8f32a0333c541a786670539405e29b834ea02b392c72686511c91162e2c5901385120d84808c37f1fd13c0e781853e9fef14ac7fb4ffb821e3fea807c1c5201b17dc0ff4fff8dd61622651ce4d019e328a2c5c4150b1601e42b785830aa63f8a7f6c0c90442020c128458b8816)) (q (ReplayFast.packedGroup 6 0x1f740968767053e0c1417e8dd28e3f37e431ac5bb03e1094e6fc85e1081637741f8825283e317840e0905f03e1143e6fc840b1bba0fc41db813f00b60b3c2878db7038a17e47a080770fda0fbc70084eb0bba3cbc66980e3005207fc06281a68a1f0fc42058ddd1bf204fc3f68e010dba0b546e985e1059e16ec02d863519a600e40718f8d09ae18043e987dd0f5e143c25a84b718bd18d609f87ed1c020fc42058ddd1bf216ec1d683b700b612e466c87850f021eec3fd87cd0f5a143c26b868107de393c2f886351bf91c761088dc08dbb37e42f0813f02e6094e7978cd2827f417409f424d849a0cfc129413f9a1e1b7462d8d0f1b6e014c6fc85e103821f5c70084dd027e1c7438f87dd0ede1cfc3fa81f3193e1a2262dcd0f1b6e0b6470087d798b61f5a62fcc5f1bfd1f5e6878db700a6057c6fc8dd30fae0b4c1f88c770e7e1f7438e8167027e0edc81a47d79a1e057c1db8df91ba6059c82e8db7038217841698c650e861dbc3d887d71f6618046ee85b5081613dc25a850f206b135c26e82f11c013fd67fa850e99b300cc66c4f8f824e007c0574f7d80be37ee2f88f5888a7177482f8c5882bf057c81a90511a1e37e40af815d0072038c7c785b50b7216dc2dd8dff1bf6377426483b502520f647be84531de93e3e8288d0f01c6016c6fc8deb07fa32340af815d0f13177c3c48f8f0885414636e815e9ffb173c7fe4efb87063bea817c5f30c893f6e14f812c9a7f1dbc3a14c9f84aa1b2431f864b1bf9057e0af8df91bd6177c1d783fd193e05e40b98dd31a1e136c1f0878f0f761d0482e901f1b6d327e6468df91bd60ff42ef83af1a7e327c68784db07c21e343ee871d027e3f6c7014d3f991a37e46f583fd0bbe0ebc6e98c9f1a1e136c817901e993f37ac6fc83fd191a057c01c85df00b6038c6e087890ff21f3c7d984e91dde37746ff8dfb076a0eac2648f7d1dea3eba3c4c1c1075e1cec3c481f107c20b3c26b815a991b41746db46db830602720afcdeb02be334c36d8e0118b71aac70146db8db637e248dc15b003e032236dc3fd09b23f9c3c487f90f56143c25d905088cf15c437b415f9bd641746db815f1a7e37e46e983fd20363804669807918b637fc16484e9054a12ec3e9891b0fba1d9c3d78301037a144a0afcdd319a637e42ef905d1b6e119c68784db02bd119e6fc83fd1ba641746db901b1c02119c3fc87cf09d2327a233c05b038237e42ef83af0e761e240f881ef07c20b3c12a84d702b6007c23380c91919119e05c84671bfa1b6c32750638bde183c2d94f2f80663ecc7978cd89f33158c7cc50619fae417e7e58600a0bb08146e0462d8ab218b266cc3ad0b763362827cf0b07212e761d7904e800f2e7425a8007054a130c6ff505b8cc214fc07584b28757091c1d5505980d63d0a262c0e70a7d12fe26284bea0af070412d81ee87830eb41e05055838207c280fc1c10bc2407a829c5ef1fe5403603381c505ce40322c7c5e1038207c43a1876f0fae1fd42c750519bfe1ac4701504f89b60f82826c0870a7d13a62dc844289c713a427144ed876e01a427683eca097014c0af50498aaa133a823c5ed208b0edc02f83ea9bf337e41098dc0a0870b547d88fd68ed320043b48338a08316a4324503f86fe068281ec03900f540ee304807aa0730edc2f6841107d5135634f82ee89a3134429684d4a037015c80d50378d3e13d281accd302d634fa36ec1651a7d1b6e36e86db034d40ce1da83d6a06305bc69f502f9e660f82816c5570329409e2cc8648a04b14e429a84eea0470d8c0c9471b86f60ba419e83a08b231fe438d458d8b22163480fc2d303e13ff61da80431ff90ae615c82b1069d406e7f38f331faf07047eb4ff185aa0b4c7f88e00a0231e0425c87fb0f5a144a803c25501913cce799878e9ffb114c1ea44e389c614fa7fcc68f0b653fd626b83ee827b000c09e4fd78bce3f5a7f9c60f0c913e360ba8f8c9fe313b4687468d844e0d3a344c68d0b261a227f5c1c10bd207c27f3c3af0bca13641f04fe1871a15d40d24fdb85b21aac7004fc99f6231da7dac243047a0d3a62fc2bb025904e60e0816305a604e462f81f09e671eec3a04f13848e114c0594eef8b6e1802327c5ef0d4616a43274e759f7e1f3a727c1c10bc21652697c3ad0b8612dc1e044f7876e102c7e444f589ea14cc27b4d2180d63baa678c4a709e533b632f85d30b65336625c83c0994b0ed47774c5985b231da09dc3af07c204ec62c878c9373136c4dc42f18bea017c1f642ef85de0d0c1784c9b806e40aa63cc1bf1f6931de0e08c6498d71b2412a864a98cb178402981f087cf0edc1f3415f8382037c0af82d303e204f462fc73f18b31f7438e4c2b80ca0faa166c1db024a0b26166833d059130a62a78c258ad6160a60fc14b0ae613ca3f7c4970c611f2e2ca86870f961fec3f74aff86a60d54524474981c6049a318c54f0b0518b600f80a31de9162e31885990c590f1e3f18748831f06540718ef4816f01c403b8079082a105c205858b016e0f1c108820b040a063c2c4839d1a41063e789818e8e9b1df43a64997835628ca398c1b91849063e19d833d076a1bd48038367031e06840d282e90ae615d464d86ed0e62034462c8c5e8e63319474e8d2f09b6058c7fa4191818a0a2a0c7c6f506ce401c19f833b076a0fc40c8873101c6) (ReplayFast.packedGroup 6 0x1bcc7c382fd01e611e404e415f84220f7c038807900ee001c205815e984711947a285f11c091fce3ee877f0c9a002c82a80dd059e056a0afc3b70fe6308c071815b070a3d143f681a70b4e057c29a8f669847308c65a816f1999308e0b6816b1a711fce3f983b7101e308c0ad8029070a1fb40d3815f0a6a0232611c80d1022037407180eb188e30ac6648c2319aa013c03f802f18bd30ae62384b911be13342a7855511c223742bc8c2a988f34ec6238ccf030615e446787f711c1316e08880ee937316e430047dd805e316a1efcc8d190a084c1ef43ed88c6001a1efcc8d191e0f7c63d87dd1a1e001c1f68c8b137231f40b28c7a87db017c1f68655192537ae01e85cb07a936d62318db49bbb17842f48dec9ba70d8c0cb4d0f98ca323464583df18f6136c68787dd000e31f410987cd1281343e63287dd02ba0f7c0038c8d18f6343c6474c8d98ca1f741ef8007183a033c6464dc19b9e33342878dd49b6f0a4c0774d3d852e03ba689c559032934462318c4898bf317c62d4d0d8aaa133429c8456991b334c6464d0b8a6a160a684c4631a19249e16989269a0b34446848d0b1a2634142dd804f0f71343e645805509b6177c1f0878d1ec614442bc8c7c99db0c541774cd987aa0f4c2e984ce99a715bc0d14c9f9a1a37b46e88db51be6013416985b903e132364a184630af234f263bc4c91949319602f8f5e8f8b017c3e24b9b8aea06a23fcc4631bd91f66213808c87e72e6c29f43df8fb2016c1f987c507be00e401b87f9000d1f6602d83f30f8a0f7c01e87d9000d317e005877e985710c461743f38802001c1ef803d006e0fcc01c87f98ff230aa3f9c7f318fa033461743f380b60fca400c2051909100602d8f5e87e73d7c1f98ded0802376a1efc05b000e0f7c62f8f5f1001317e02d8f5f0422321c626c4631ba10fb62f883ec87bf001c1ef8c4c98b710c47dc4c4d80b63d7c615cc7d183b118c69e43f387f60fcc6ef4a158b9e0f52400c7fd000d0f7e02d800707be081440043df87be001c02d88019ebe1ff66df846319091f7623f80068faf1bac1d443df84261f5c1ef43ef8dca16221efc05b1ebe001c03d815d02e6121c00387f907de25043ee846307be320c63a8c8f203615e42878c97128632242f785890dca0f5c79382cf0d450fbe0038ded19a20fbc7fe87fb8cae37ba3fcc7f30ff6118c63a87f918391fee6248cd10ff315e40c1894311de1fde2a981948fbb1f8c3ee47f3819e034460e47e388c6118464947d78426016c7af87d7000d1f7664584651be11f661ff83f91bb51f5e20283f91bd91f360678c848f8b17b41f643d780ae0f5a3e1ceff20b504ee02a813a8273178409c47bb86ba3b323dcc5e120c11ede0e28f5a8f6b06c476743e9876a0fa2274c3fd09d11636029858c8de30ed467641bf837e1bc23d9c5551e41061e0be81868f63156478b41cd837e07320e9c1bf03a507460df81d0831305f40c4418b82fa062a0c2c17d03090ef61d683bc87870eb41e147af85ea3bca0f9c1c103e507ae0e081ea87c30ebc1f041ef838207ba0f6c1c103d91eb61c48f048d9b1afc36646d38d7e1b4a367c6bf0d9d1b2e35f86ca83b30a0c0ec46d18d7e1b423bec40319b11cb63be872c8e271df438947158f8a1c52070c7c501c11e863e287c28f2f1f143d046f98f761be23c7c7bb0f1d1e563f187968e1f1f8c387475d8fee1d72377c7fd0ddd0ce63fe83388f0b1ff43ca460d900218323afc8010ebd1e063ee87f28e0b1fec382400b8ff2002a306c7d90c1916563e685948a531ee4294476b8f6a14a238ac7b70a511bbe3d9852886731dac19c40e18e2a0382005c6ef00151be637c800a8edf16a4314476780ae3faa178c3b705e11d0e1db8c2a83ff07140ff473b8386313238fc6c51fb9073e2e081ce8e3b0ee47ce46e186fa3c7236fc6c3142919ae362866a8453071c11446dd8d861b7a30bc6c30dc110ae1dc842a83c7070c0f143d3876a0f4a1ecc3b507b117e6363861687db0edc1f6429d83920a72259c3bb09650f561da83d489db17d4276458f8d863ea2035c06b1e8113ae1da8f7287af0ed41fe8feb03e21d0c2da876f07ae1ec425a851287df36d46ed85e10a1d0fae028805719050fa622583d482bf0d241a282ea800f001c6f5815f00ae3232129c4a709dd04fe0a08028800f001c81883e8800f094c09f805b1dd6001c1f4c71d1ba5001e09f825300b637e46db85e10bf2163c6db8253076e04fc02d83e91fe237e41f7813f02e6334c12983b700b60fa40a283eb0b2e169c275803d09ee0f540148427000d163e6db8253076e04fc02d83e91fe237e41f5859709ae1fb47008fd70b1e1d0c39d84030ede1fe46ee87b10fea1d8c27b868905fe12d4364838f0a1a380c345c5770dd917e603d803d00723774669850f88063cba1f7cddd08061b72129c13f04a636dc1038dd30e3e05cc07180390bf2143c6fc840b1bba16ec1f883b700b61fb41f78e0109ae1774300868b0fa60bf43ee829f0f5e3e04096471f84a636dc2fc8df9081637741f883b7027e016c66984b919b21e043fd87ad1fe9094e6fc85e10a1e102c6ee85bb07e204fc36e87ed1c02094c01c80e30e3e1d9c26b8009096a12dc0968dff053e0aec6e9868b05f91d9e09f80e30072143c6fc840b1bba16ec1f8805b02b618047b287d3096a))) (q (q (ReplayFast.packedGroup 6 0x1366d181330016033c758804d1d721064669849e809b013475384db026613d40678eb1001632bc0b283fd0bbe200409d878b0f1a000c79d8f630272105474885bb077e10b47c24139928206841c480c1152901360678eb1001632bc0268039081e084c102821104163ae470e8e7d1c0e407c16981390b7a1cf400181f11ede100c0e88e91054631dc75e40cf819e3ae40058caf08c63a9c07fc05f2071033e2028579001632bc067816502660eac0bc8e7d040a01e44938e1c8017084c75c80ff1d22100c22380ff1d22082c70382131d7209b4639802d0b7a084473e800b185600e47588cf718f21cdc7b883bf0fe710b424d444781fe3a441f88077001503fe1058e0704263ae42de80ff042239f41028e1d00b2111c1f8807908163a9c62f805703e21f3c1698c231a66007c3c44447807a082c70382131d7209b4639802d0b7a084473e82051c3a016403d844719ee31dc0b98ebd1a660a8c02981d11dda407a223c2111cfa084c75c8059040a387401e807b02ba082c70380ff18260a8463c87351ede3e1c3e882fd18be0b4c20283fd1a663ac4753849b093e3d7c223843b0ad63dda3c1c7190e69002e00582131d7103fe2f0802f840a3872005c00b04da31cc01787f302ba03746268cf70efa12e43c1871901fe060c6d14c4d8fe605e473e8205189a38723f9c05900f6084c1028eb91c3a09b400585e118e6007c62f87d10f9e3cec61187dd1d4e103c758400b84da31cc1028e1d0bc2002c75887dd1e761f4462f400b84da31cc10282110416381c01685bd1c3a39f402c8c7b081e01e475380570fe6002c3c48d3298f716f42f0807b189a33dc7bc8c78989b05cc699805305a618d2493c2ef124d09b61368c4d1d61312608a8367102315640cb47f38b762042136c08300b2081470e85e104da0fc462484151d4e3a4461187cf0fe509b602c80831d7e00dc2f0807b093e126c064857d089609b474881a502e6143c67b4c7584e2032262fc20b1c0e16f43004c4980b2103c6248eb0989b0164624ce570caa3aec623c271205130ae01d8039006e381c67b8c730fba1e1c37d8e5718f2084473e445f80ee3a446578e57009e16ec2f082111cfa18d4287860105a633dc3e88d3302e63cec7b780e30416381c22cc0350782074425a8fda826f1164297845e801717a402b81c1075e19347df8c230ece0f8403e81370015308e2f480570c9a401c0f74c1d84ea17cc7ab4b9d870a0bb2400c05517390fb618683a081870fb440080c2934719546e347fd8f021f4a38fc2990e3d1d0611385b287db0fb43a047fb89920f623fcc5a10c4d1f8e30a808504511d06061805d040a3d0c6df446586fe0e9a229c387069d0fae7b1878c87bf3c9c35143ab99a62382170c2e102b5091e029901e82bf40443be40cd8be23d12061c3df0c120f7c00380cd0186085c1ef800702be1ff403883f10816091c6418c890b76114c64b86ab1931091e2328dbd0b76114c6e586ab1b99057e06183df000e085c3fe807100f201dc1f8840b02be31ec6418c890bc216ec2878c7501c63e34167830503e204b425a8f6482bf11946de85e1009e16ec28781f1059e341c7c68cca81870f7c00380c3019b323c2318ded191e01c461140c3818608441ef83f1019a320c64380530bc2407c16987410f1e07c41f885bb1912102c5ce8c8a819b030c1ef8007019a36d40388464819b0844066815f0422373c2dd807107e2114c6eb84631e8e37420afc5e1009a01e41f8901f05a619343e7813302ce3ecc0af82ef1bce13744d1415f8c0216e42dd8de50d4a37a2066c21100f20fc42058c4d02660b4c2318c9f02ce0eac62480cd1bee235c35282ee818708441ef8007018631ec6418c8f190e057c64583eb0422321c0af8c8b0bc20fc480d8c97048e1fe43e7864d03de09543f1864f0daa32623fcd01b192e13a464a86a51931091e16781f10fc616dc2f78c910c1e1a64322415f8bc201c403c807707e2102c644850f1f6631d43e980e31f0e056c16786351eca12d40968c7d053e05bc17e40c387be001c0618d09042201c41f8840b1e8e3412061c3df00e201e41f88007048e057c3fc80071b6a377402780070186056c16787fb20a9030e027800701ba038c3fd80c303dd20361c686f38aea069a061c04f0382001c2318ddb19a20eb42dd80330c021f4406186f28ff719343e784631bb61fce2dd860082bf091c0af83df000e1fe40038db500e201e41f8800707560b3c3fd815a87570eac3f947fb80ee007c789800708c61fea3f9c04f03e216dc2318dee848f057c10883df00e201e41f8840b048e36cc6ea8dcf009e16ec3f980e302b60b3c0f847f39baa17846e04247800e308c123846588ca3d142f88db8848f178402782470b7618d428787b9059e056c07187ed19ad091e027824705aa1fb46f3424783e216d42db8de1048e19547968de282bf08441ef807100f2001c0af87f9189a20346888db50382118c3f983ad1bb520463e784428fe701fc0278ddd08c6376c01787f2901b0fc403c87f900e201dc406816f1839203668880cd102220346da804f1bba118c61580e302b60b3c0f890550b721cfc6f98f8709923f6c17e4c2b80fe013c6ee846319a200ac61582cf05aa056c6fa80dd0df21f5430085b91bee1a946f94c2b80563774027807f019a415439e873f0e0a) (ReplayFast.packedGroup 6 0x1a4c0fe82eaa15b0d24128469d85660942349c6930d3a16ca855c74f0ee12e761488b9ca1530d9c0cb4ddd86f237727ccc6bf1f313cce2f48f3282bf100c0af4635880618d2316c00f0c59421e1bc8da2a0bf16e4839505d8b8a421a81ac47720693fd60d7905e9bdf15a47fa4de7837a4172699c3671bdd1b061ad8d3285c30d946f3417f81d20b82070c17f01c11836360860ca14f0d748354cd186ee33420f7c05703dd34162ab8d04a0c70dfc2284deb86c60e6a3fdc5d30ff51cee20b8dea8093012439d46df87021b7c83186dca14b0dfc80050a38a8a122c2bd506b8a9a41aa850c56f0b0938162b184831c09427e0cb819901063d3284ec12103351ce60fa873899a3159c668509b8ada0e1c36e509986aa0e4284bc7d120e542562a58fa89ff315347fc4dfd86d237f27cbcf970d9d32561c18c94a12715d41c686dc8a53107c2a485289bff14ac299867b1bfd42460a4838505d1423e24780d69c0f011c25f8e069ff3025c0c44b9b8d2a3fe254ac38d1735113e31f8a9488831104227853ea11b056460e41ff83fe069222ccf3b1ede11623fdc0470ff5411e20b9046a117016c071817302b53cce4008f330df542262f88644a10f0a9c0e8508585a607c2639c5e900ae193463940338b8e00ca841d08311aa03dc474508381fa03e44675081889213aa83fc5ef0c911c5e2e282a70e2d41f634b84eea0df173c01e841520dd41ee2ce85ab0c5541e62058c8291ff24f4477809b11fd3e7e7cf8ec6a073011481c5077808e1d2283ac60f1f9941ce2ee8600a0e3077c124506f88920f52836c2a305aa21e2317c5a10c5d013626c804d1fcd41ae04d8188a0d315cc34f815909e5419e1ca87610ee9419636386130a7d41862ab808b010614fc1a08198a0bf151c6994447824a111a82ec1b50376233a82dc15302ae00a2828c5630d7e05f42a386eea083129c266503985823e0281ac5451d753fd610d80c11fe940c61c2857302b20692588c55f0ac62c4280fc54703663ea2808c38502920682803c5730296068a3d4c6ff0f5140062b9814b03493fd61bc863f13c13fc61c2815503413fae24285611fbb151c0d98fdb9f523f4e3d3857a8e271c4c3e34fb98152066a11cc5390a6a13ca11ac239065a08d27d4c35d012a06227cec8530366206a7c8c49f026d3e162d4867c9f0317540f14f79871609fe34b85710db909ee13f834504f53dde08b902c9e3f0d9c78f4f7583ea0bba7b9c61f1d713d9e30f84791d71185e2b686e50716185a7adc5531ded0a0631f8262840709f410182809e8f0e043748f229dd318fc77486d29e570df47954f439d7e16247a0c55109353cd619386eb07493bae1938eea9e5f0a1c1d04f278dd61612791c35f06320e92790c56d0b093c7e08a81928eaf098c3ab846e9e3b19942594f1786360e92789c67f1e3d3c161bb8df09de70cfc19d833d03ea09e436a82ea9dd70d8c1d24ee58e9e098a76cc63b04bd3b3e1bb86ce9d9b086c11b4ebf8ada1b942c24ebd8d5613d275dc41f08713ae61b986391d6315a46e84ea787263a463b88ee11be139f637c85949caf0dcc3674df18ad237c21f6c37b07d91f5e19387d6996303046584e4f87b613ba70ec291058d381e2e790329c0b18e46e84e0385ba380680086ce9bff04742674dfd8aa63d4c0cb803f0142041c0144df98aa6065a6fac56d0b0537ce25580ee9be318e43684def822a0b1a6f3c1d50589379625384f09bc7107c2374de1823a0b1a6eec63b1ba1325e2cd8c969baf0c9c1d44dd5893616226e8cf230da10f7e2f783de9b9f0dec18783a09b8315bc7784cd78d7e1a0c1478cd69b731e7c2344db58ad236ce20f8d109b4718fc3684d3381ea061a688c6d10f3e11ba687c4a7099534261c086e9074d3416091819699ef1c544044cd78eda1b4a66ac22f0671334634186ce999f1bac6574ccd851e1da2664c56b0b09327e64f8436996b03f40c54caf8a9e16123abc7570f45327e3ca8728993317d48224c978b52189a181c37b06063b6264ac1f504ed324e2a9819899230dec18683a48f8b10443e24c8f924e0a8c3c14c8d806a249c79a8d2e9917018477241ef8bd207ba644c0e5053930760318c1c990f0ce43a88262990701946fd4c7d8dfe1daa63dc5e10c0131de2f08fb298e73f4c0f74c5f8b464102611c5d7184511662e38458989b15cc0d346638cc60a72615c5d700920f6230ac6150451039e07384b29847012481947178e2e0742209c5cb08260fa2609c04718ed0fa602183e892831e543b544098b961022493c2a30b8a07422fcc4250bf11e2e14882ec8f0f07443c1cf9105f91c5e3c18102881310241ea403380660a840e846fb80a60b4c82a445f8a5613ca1e0c0350b8e0f0415087870df60742005c00b1cad0f0625c83c0888f19ec26843bf854231e47c88300875700ec126426d868a093a017c76d0d99002e005802e809b1c5c3c6400b8016013467b82130422082c75c8e7d1c0e178463c8f7518bd04ee2f080cf98f216f47bc400b87e2002c657804f009a33dc1098eb907fa1784753805f0422082c73e8e0718f21cbc32681ef04b637ec75d404d8072002c657804d1a66016c0b980e3019e3a9c028807b07e2084c102820b1d72387470385bd0f11033e02d80ce82733dbc0e840cf801601ec1f8840b0822081475c845f1c39)) (q (ReplayFast.packedGroup 6 0x1fc01684a1085a027a699c38f22562aa40fe89cf03a60d943768d3301e205c40999109152944ae1c781fd139e0a0c6ac88c711860be419a8af4a1a7029c1244ef98d3e05641764d33a1fa434c59547f58902036219ac29103c23bec362912a85b70dbc17c839483a7074c51982b186ae3b5a157c75f0e9e069c0d280b90266097419a82da83a72ce469987f503a60c2489641d387161b0c115829f1ad23be435986ab0d620ac41578d5f1ace359465c8d370b7212ec32e803103a644fe3f58670a25b34cc361838b224a07f41c585750f5a06940d3815b224f09c423347f58fea2ce276cc6ed21851fd669986c31df634cc361838b224a07f41c582550aea1eb40d281a702b6135c2338697211a09c46b38d4b1ab20b5434485e70fea34fc0f64d33863e34ca3dbc575071a1eda699cb3903aa07f41b286c30aea0e340d28f15220234cc1488699069e078417082c321ae0bac111867b0cea17cc2d98015025134ce1b281d503fa0e342ba81a52202069c03090f10f6e3b640ad86971a6635646a58d6705aa2bd2880c29301c60b0a699c575071a06940998d329db30e641cb83571db134ce0fe8d33139e3c2617c8af49db325ac17c8a069a671dd439081fd139e28cc0b880f704263e5459847418ace421a37bc64b1b551bce827818483fb1bcc1b988c3118e1bdc1b381151e1229dc1aa9157064244041488d33058619e433a81cb1db22aa41c181fd0d8e16843a04ed984363b643a28232a2031bcc37b8f0914ee0454190835515ea0dcc1cb91010ee13c2619086f7022a449c1b388c711863c24148912ca2570a4477d83830d8e07f2784c3210dee04541b390fd1656231c46186f30d922bd4376848f03aa0b0c1a18349052644ac55482831ca63c2425080a1014e01c4014512ba1fa2cac24788c7118618ec880870b0fbe196430c8251011e028405380d7005202e40a381a0a2033b846688b35218f052c0bd4ed98e9e42440f28ed8a18b19ec08e82c88e974254598472b812a05f4395823303960b0c164828d0cf61da4598872321291cae0be87450e961da4395828d212a0b1c33d8b308def28cc1ab8ed70de71bdc379848714ee3124595858b1ea3127430f8d928def44ac59c838b14660d5c3798a77012a1bdc3868487218d1bde53b8095118e230c19087250e8e451c7fc90951f522cac59885410cf637fc26884cf0592175c25481cb046a08cc30c8219218a2e6c37b46f3a2562ce446388c3227e0e2c89283211ea219e489186f29ea30e2c7a886430c824402895c32122560a4459c83870d320524176512ba25644e459c5157811e02640cd8559165544ae8788b3914662aa4895915683bb19e40ee82c8a2af29dc10d809506ae0c841cb87b50ee6152c39287471662451c119867b2265454e2c790930c661a5c59a80c1090e159406b870b0e1a1e6c392846f0a320622895d0f114660d5c19083970ee21dcc3bb874f0e4a1f847fc8b2b22a644ac04781890a962cc433d915583aa0b228a9c0f1023a061c2a58b30a2570c8489388c7118644ac30c86231736432e86590d6a2570d9455480c10c7a098c10c912aa2a3444c7fc514f812a30ca8a6c4870f75452e0ed82c8a293072c162514781e204740c381850a9602545364ecb812e3b2a863d0c701ad451610e863704c5450e24380d6a2830d14128513f8d862ce289ec119058542ee53b90bb2156426289dc3571ff142ee55490bb14ed368e2b48da2a2730e342ba911ea19b07d417546f3a20e1bca082d0cd1015040638787770721000e0828003020144de296853908b944d608e82931be544ce0e582c8a2630724881512f890e3572896c38502920bb4349910b8d8e442a0f0c36503c219e416247018e02036209fc147027d43f605690fca25707541285129871a431a893c1e10cf20b226f9c1411be544961498ef89ea30e343618ef90526163c86b86a522463d44883c0c7220d448e0ef811905913ee608f8fb8a2430f1c394511fa23a3c7a12cc2590ed144760d3808321d5446e2ba8ef0a2330d3c0d39117811243aa88ac10d023e00a2889cf0b072d444682d81a4a21f14fc886c42721d51ede3db80630de5409e2cb9026a177086c85d510b84460d3a884c0b9090e0362883c0c500513c0e0d28f0302b5441614a866a88cf1a5c2335103852600a2880c3651df23c5414a85b2a1ff02e406950fd8ab2066a87dc08f033543e608e90b09a0b15641b38d050f62065c3d6862d21ef043401447018e021de2114c425084e08a287ac19721ea06623a0cf150e820d3a878c37121e143d601f80b2a05706640cb803f205543ce7858398a1e30dbc54350ef852a0d3a856d0ad059543b61a78f15044616ca875c1a5034e018406450e980b23fb248dc575071a424c0d281a70d2e018448d50e7803e056a776ceed03a1439624e8d9aa1c7016454a50e1893a437e2438e52a1bb0a2c6b450dba12641fc2c750d9855e0d3a86bc575071a1b8a37bc6f721ab190c2d950d3818211ec06c509f8aae427a868c47b1d7517e611185f8a19f19b485850cd8e060e52865c633090e1962864c369015a093a863c0b90de5431632085f8a1870a0c6b450c18d32424a85fc703072d42f61798398a177030413150b986ce341285bc365024602b40cd50b5823a1342859c63304bd42c61e284d0a15f182435e41fd8b66) (ReplayFast.packedGroup 6 0xcf4176471b969a2d3c19c46cb870a4612329cecd224241aa1d1c325074518561c38699051b1b9c36e41cb94ee072c5898a3322fa18540698adb0ca62bd417a828d0eee1c3c24380da8ca70d740698adb06261a643298399072e0bec1b889cf155205247ba465386ba034c56d87730eee1c94387818501ea273c0a490ff15291856589835d23490f7e01f8f8e878f12ac254829c851b0dbc84c4273869e09961398614846b37bc53b41cb946645f4069832503962bd413286e7167208d45548287051a429459a86830c72359c1ef8d62851b2b6c4e782f71ab108d656d835b02fa29dc10d823504be429459a4265864a09943698aa884cb29dc0698adb06b605f410d8375046a429459a825f1672163c40686330172462212fc3750c76159c66b423586ea29dc10d8adb051e0d6c0be89cf05ee03d40c291330e45072e19280d315b628cc1ad8a7722fa452459c826504be2aa414381f51dbe1c6c33f86a90d3e273c10b8b3501ea072c2b381850e461ca4770870f078e1b2c06d8653046909961928a770da62aa412fc21b22922ce40698adb06b605f41bf863b04be1c8c8a18185017203d480889ce84bf0de435f8ee10e9e1da412f828d03ca3ba413282ea9dbf07d4143837f1dbd400e01d8f808e37052438d4fa786ee1a0c8018cd08da70a1c1d442658cfe2cd42b386d284c3099419782609737466c29c8fa68bb31aa43528b9b079e1762833d0670f5d46f633b867321a946ee33b86bca3730d6c2a580fd030d03963478b9b053a0f3c07284d0a36f00e409351b582820a728d9c5eb0d453c061c88f01055546c602c80c8a35f19dc2d951ad8042004c05851a786e637c286ac64121a939ee3a58e7b016544f600681289dbb0b1c02282c48e97005c00680b283fb008c00a80ae839b076c89e40d381a607348d388c3118e29dc24391ad16261d2c6bd81fd0aea203431982710172357424e8d0522fa28cc76e80d6a35b0c6c8d3c0d30712073453b91ad16260d5476b8b39235e469c57a51af839a29dc8d68b1301a60d5476b8b39101a02e42ba87ad090e07f44e788c711860dbc17c90991ade1ddc24e870f1e1245f406b51ad81a60d7c797c3891e5d46ae29591a99936069a8d3c1f522ad1d2e108874aa34b3b5c59c51a386ee3ac28d0c22501461f628cfc36f07213b7638587bb0f363b728cec4a723370f147a451998dda38b28cbc58f0d4a435a8cac5cd0c51041608286d0a327071c0e28278a3231a0c369468d8d8e1a32758c639090e3ac28c7c4a70aaa0f1426551838b4218a28c0c15502a200a28bdc5551dc543be36290ee808300fc02082c881a70c7c0694f838aaa3e0a87bc38d223942ee00680c88c2b022430a4fb98ab20d9c7dc50b39daa3be61aa839681a7073477c8aa901a60a2c53b8b13043607f41b88355072e273c3b8874f0aea0e34859917b15e942ce34c91570dc607948594f09a1720d9c2ac8c490f6218b478440d39df21b9c0694ef995523be48c14f09a1ee42a277ccdef16713ba61c28ef8824719ec2ab812281a73ba4860918101a607f477481cd0b1e18cc87889cf1e1242ea8c0c0d31625454e1c282eaa2970de4060863f0ad211ec20f87569dd307348c680d381a60d9c8b4412382463b8a73ec5691dd108a6114834e8e8b00e4094425da24208da069c0d3146507a608c914a81a7034c0e6817d03d20e3c0fe835715520dc453b917d139e086c3a2874f05162de46ac876905f20a3457a915306761d2c894825c8e570dcc1cb41e98e562c4a0f3c1e903ce39f2899cb7f0ed11d161ae87230e8a06148998232a2a70d7416282c7039603c48c0472b95520d7c06981cd0e560a4416282c7039603c453b917d06ba463a8a4c6e721811cae554835f01a6460c1ae809504362bd41ba872b0d7e2ce437391528e5702541ae817d0e5603c40c287230e521da41e3828d229208ca8c7c21b230346040c2513381e244ca8c3c3810dce3c8a069ca33039a29dc8c380d2a31b0a2c3a5c6ed1ad1034e04a80d30cf61d2a069c7290e1e034a140c37901820a028c5c37f034d4626131874f2285461e0608aa8a30b15cc0ac81a8a307073453b51438e16450a12ed15703ca09728c0d121046545fe1bf8f18a2fb29dc04a8a32a2f70be46ac517988f645ca8bbc31f05c145d6394870f22e7030406b516f8a9645ba688c5691a2145c62a5835722df03dc0c3516d893a35728b5c5a50b561912895c36503be44aa8b4c37f074917ce2f98646a2cf14d4050808ca20b12b43488675220935ee2c786ab21ad355e6ab82d51af5459631c8daaa2c70a4417450e380b6438a8b0c1351a05457e0d28061034d45761b2811f014e064a168d029034100be168802e9fe3018c7f8515b806e01ea85bc557216d456602c902885670acc1a7402f86ea0b5412b802e9fdb3fcc7f6515785221a6417546f78c761bb437b514780b6056a896c70f01b144ae01b8248a213124c5904e7b8022056a709c575223137661448eda839b0734589828906fe3b6a699c3f10c011c1e10b805d201d074e01c82c8839b0c7c1c788c7118607f44e78365039a0be457a829105c2078433a8385221616cc34981f905d507361c783990eea1c843bb870f03aa074c0c0822b053e34cc7168dd90426081473d8e130b7a17840e687331ede1c1c3e8860107e2124c06d80d91cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x121c0038e79132f0a8467a485b90b606c44494895871a1b0c78a910b00e6265a42ec85d036222521d3c2dd01260e041b083a6940f003c85d4997a20e41fa3a9c9fb03622aea3a8cb4f05151cce86080928c1f03a433342dd85ba1d44049858f21260b7430780d3071a15d4361880d1de2069413281410e651d4651981b116251cce1b590188ccf199c14e42dd8c1e024c1c08f2315b6024c1c0860f146629dc8be90930b1e15d4406867f0c663bc40d280b915ea04cc1198aa904c72d3c6eb4233851e0d6c0be821b06ea098c64387510ea6146c39287470ec2062c11982a105b9183e4cb80908127024c59c42af8c7a396a121c56901820aba11fc35b0a9632d2049c243047e024c58981b70652273a226c3551d4d024e11f82431f8a2c4c0d883731466183c6f88eb110161c0c22688c714ee07641aa8c4907262b6c17a8af520223c04049460f848608fc58981b114660dcc554863b0e663b4c595848f018236d2226c24303620a0c8b5919921c23b4c42e860f090e281c72982f5089a27ea307c2830292472c04981f505de3c9476c86930c1e4522390c55902261c823bdc77b19a13c060e48f008e670a2c3994fc5847e090c58981b7139d36ce1bb85690c7236ca780c33d052e1ec4883423f847e0d841bf83a785120e9a648c67b1bc108fe11f8327192208fc1bf8f23214a0e941d4835106c629dc56d8a3315ea2cd40be825f050e2aa212fc21b04bd324611f830d19220ea419e8205212108fe11f8243132f265c4e74ef38ae644425bcc36921f928ae2ab8369014e42721e4c3c908b91fc61bb91908fb703d45154775a12209a480842ad86a60ab2399c64b2041090e1218b388e4302a40ca42a9852e0aa2121c0d315b6471412146f78ee23b848d346218bea3f1a2ecc5352219145e10d914a88cb086c1ac8338878f0d8c23242af8c7e4612154c3130e71096607882ac848b0bdc156424381222c4c11fc36306fe0c941d241d99656187c53b41cb85f643cc360417f893a44ba048c17f0122072c37b88c30506034c3f88adb118e08fc243880d1aba02e424e81d915ea0bd4380919e83b30a0c1c581f523961a6418990031de60a640ec90d4847f0d4c1ab89fa82ff072c8618090812707d41889090812328cc0698adb0dee15d40488ef1101a02e40e5809306a244cc1158329162643c41cb87710ee61d3c39291c31ff235641218241048a30d469c8d73039e170439987db0c424514554409181260d4419d833d22661bdc0bf86f722662bd40488aa882ff203405c80d30d320c4c86b82eb0c6607945898aa9231242ac7e040e585ea419a05dc55508ba475422d4093946608fc0498aa906e20d5c1cb87730e4a3fe459540938126034c56d4093955208fc07286f701260d5c87883970ee61c943b880d30e9e1edc0be8af523922de46a5828f04b202ea072c6f7047e024c8998aa901a60d5c1b883970ee21d3c0bf814906221a64072417f8aea0e34361918922be06948188d5902fe446211fd133162508ee6b08d630ca2357a0f3c3c7069d039654a80b901c905c600f80190191039686b826105dd038634b8cf0817b1a643714093812628ca05dc5550aea0e34361880d0172098c10c834f078e443a049c0d315b61bdc0b881cb226608ac069835b118e2aa45898af506ea0e5c3b887730eee1d3c3af87250fc246e47fc8b3116561c8407290d70c66024419480930d7217f430491090cb5024e1ad8375072e1ddc3f0870f0ee61d6c17a828f118a23043368f01055a03cc07d80791642124c32d80d9037e02ec05e8fc481232c4c1ad8375072e1dcc3ad87250ee21d7c3a7877905ea0a3c46288c10aea0e3406989cf238e20340d282af01ea1b040488093017204cc15482ad0a2e45143d785c501c219740f340e5871a1b0c78a85750d4a03941a7910b047e08ec2ec40e58aaa1b0c1e380e5084a14fa390c55506ea15d41c686c30b1e424c319867f0f5e04cc54a80b904c608641a783c720ca41fa0b8c0d315b61bdc899835b06261a6486b863315522c4c1b883970ee21d3c0b88149152a42641774171a2662c4c1ad8371072e1dd439086f70aea0e340699189139e069407a813302e147561e2849ea3a70bdc16e43a386c20a241d1452384c61d5c3a88523067133361ba8ccca2f31c3c8bc426183ca18cc13046a18d4233c21d1c3810dce0e8a8e8c669095e0a728e5c28303ea0e0c794410586e60412335c40f00f512c6258866a85531d6c14791890551464e24f8d9aa2d70e242d385ad0c8a464a76cc3890506087c0fa8c95052e45ac79446f7a3961bdc76c81caa39f169c2d68644a39b007c00880b0a2d745ac88351cb8dee3fa40e551c9a3722cc28e3c35b030a03d44e74fe986fa0d841418fe8a323159c8c8515186ae454237bcaa90dee2ce2780c28f05ea3c028e2c3531dad28ae07c8a2aa3870bd457a46f7a2661bda8e0c57319e145d61ab9174a15742ac1305175812e45d47fc51bf85f6413c3605099817242628c4d18915b546960e181c5042d46264e782fb162545d62479174a30b107c23d846e955718e431e8aaaa293075c055824ca28700dc0585133a026072a78dc37f1e35448609a8fa6a1ff0a5c176509983ca0982835c48708d11c463888398a0070c4c1754f8f87e2127a766c49d1871335e8018216969f163c138880c969b) (ReplayFast.packedGroup 6 0x7b40278bc1168e1b0c1de8bbf081641e4574863f17950ef6000803b0a1e3d946978b51096a2f341608173151d07be3268bbd0b7e1f4479d824716d23efc363853d0a6e14c40e181ef17820edc2fa84ed0c4210bc20785d10baa2efc5e18bc7077a2f320f7cbbd048e2da41a083470a621b0c0f787670bd2095416784d70c9e422c5e58b510c7e11843be8bc3177e10541d0819716f6251c57e81b1143d16fe0e185be8cab08341058201041e070c3e78bc517562ef42dfc5bf179e17844dc8bcd0d8e31dc5df8eef0de22f1c2f7906f0bd72f2c32a8bc28b7f17843008eef0b762f1c5df842f20de2f0c80d8655178217c45e5442f8d8e1b140e183b50bae16ca1dec5bf096e10bc1de45c397b641bc5eb45938ba642b22c8c65321d5163630f894c882712dc2e18670881b06c47fc43018c763e62146c381051909362b7837f034904f6354813d04260824708413d8d52093409e82131c7104f6354824d07e204f4276821322f904f609e820f060104f635486a71fa20934356813d07ea3aa42068eb686031aa47e8824d07ea12dc2098df71a5a0a8c180441387e217ac822413d87e211d4746820f04121f1427684d708260ffc7498de91cd234a43b182d300a6059c2c8813d191d104e1ff8e16849b093435482130826394a180c1670601104e354821307f245a2180c2d305fa1d8c180864d0b190c063b287630fd219342c9424d88261aa41098c5704261aa41048e1104263f44354824d02de35a2126c20f04261aa4126802d1b99093630383f1007a40cc209906f041e084c35486a71fa23ec472e824d0546249c647873505a63e1c1808e591a3e08c402d8d6900f643147bb88fb036227527d8c20f04261aa46e64e9d9f621d9a746ce8d1d3a0ffc7424cfb85420a8c67d517d9c8e0fd471c4e8d87b60fe47465169a08e391a8b1c05900f53f4635486ad042638b22f4c5e91fa13a3674683f51d3939a67348e931bd234a470b816705a60a8c17e45938ce2164c37d47eb8fd607428abc2a719cd103602f840ca2273b0c0da9112a2931c943df8ec6a27b154475f51338aa2161248dc91b1cad44be29c852f0995448629985809d5f3abc25b8e88a177158c85d493d8aaa132a248c491092a24f288cc0071d6e0a8c73c511582de364a888c019227937de6fb83f51bd13bce1bf8ef2a15b153c77141d586ca0754856510f851e44826f0c291060e3782886c28906c20fb2884c3890aea20340d28141220d440e24186391d8e19643f087c0a1fb0bd41c950eda06223aa3b6c6bf04361db484350e786b6061a76fc30b1dbd4386184915683d30c740f44df3821637ca6d1c3791b4541762a790a09feb00c482e44b186b63fd214dc29b09611e2602b878885970d9c88a9131059526a68708af90a0e26a2870c50b0a0a26b2540c3771501413e1ab904e95170dcc1b8836f1515437e60982c2a1b3151c4315037829e40da869d0d3163a13e458d50d389fe141459750c586424312827d04f0311430e3df857a960b2c2427c8b0e90bb2c1442e50c186ae3e8a48dc91b101142ee7cb857a86870d0c19d82c4a157158c1b98fa28497070c125509d86e63e62020c0411fbd3f561af8fd4a13302241a750678a8e23da46dc4c908ad0a4e255829290bb217446d4e0186ae0622125c1c704952c16285850511bd0b7e1bb8e0105bd26be4d789ad0a022c124d7c50709f226ba7f6cfed138e14045974fed8a0e13e44e54fc78a0e2cca7e2c5470a8a150c5104c5b86ce44c416382c50386445222ac55908a907fe2fb900d03fd0a4e1498c5a8c5f165c31749318a8e151451248ef91de24c40d98a0c91df06f40da88ee9f6b435c1c684ed03493e161b290ec9e4b151c2a18a2c9e4734e41188d729e170d5c1aa89e2856f0adc86c44538d860a442294f018b7a3b6602990849d6305cc0d24de78aee379c37a88ed035e2362031c06100c6458a753c09713b133d61aa886a996b0d9c49fcf1522060d3a48dc7a10af522562a2854316492176283893e8ea30d5448347338e020e62329c01721cd183e33991ae8b9b429c7858ef8878f026c30f86528127024c0d4424184820f1a12cc66d04b111962e68f850c4d11161478464862f155c0cc42dd8ba2078a024c04903c6174422a409385ca0d3a048c0930d8602442ba88c7101a0e340d283170c1e0b7418b83291c5a1ccc22291c315b50c5e16e80930122231c39983171235077618f81dc862f0e342ba81a504fe457c0ad80e3004a424c347858f0d86435487086070ab239540ca83171e05183e78f836700e6020c78a813e888b024416e83c716250e9e0eb90d2862f111421f8e590cae394a16ec2dd01260e342ba80910d860c5c3a881a506d20e9c463860e8ea7029c08981928c1f2d3c1c68575034a20342c79093112a1d4c172431781260e342ba80910d860c5c8af81a5074e0e34860827f02b50e9e1b480e901c63ed40c9431785ba1d4404942e585ca183a072c36f01c90b76049809106c645a418b8241a1260d8c8b4838d0aea0694171915f101a163c361860f069e09947da819304fe3e32048c091074e1bd41208079093e437a120c093169e0b741208753a126163c2f78575071a457c406836503aa3fb2120c09301220e9c2c790930dea217416e880d0aea3bc41c681a50282183c44a82410ea60ca403c8173093e)) (q (ReplayFast.packedGroup 6 0x16be1098c0f048e017c1fe8bfa848f16bc1238213181d091e5f181ef175216f42f086010fa21f3c7b7864d18f2091c5b28b730ba300e402d85ab82e601ea2d2cbe30b4a084c60786bb0b5616be1028bb68b5707bc5d485bd0bc218043e887cf1ede193463c824716ca2dcc071805b09da05cc3c48bfa8b4b30141098405181d16762428ec4876f26bc1db43bb8012174483a43b7960e2c3427e89b080130eec0048079114d08f62428fa281630d4c17d839480471a7c75b40099f1e1fac01188cd0fd615dc0048645004f1bb48b240238162231c004889b0376212200ec52b21d5002641680b1118e1fac7cc88cd004e0024769801d00123fa401140278c72007405886451cad007600e80b1118e06e4424401d8162231c00e87eb004e06cc43140278c8a00242d5859d004702c4463849521b223343b68876803b02c446387eb001219142d5859d06c20074011837f1e363fdc00490a506fe19142d5859d06c216941db8027003a16bc77b8f3705a208f40a486a3053a0d3c45f8937119a18ec43b48138ac6421a3b6c379060116ae00483611e5600242d2801d221a3d5a2cec37d050a3ca223ec5631a51002600480b1118e20b44318feb10dd0ef61ae916e87730a1c775400980120ee405888c71172141c42443b986c6155c1de8eff064a3cbc05888c70fd600241dc80b1118e15cc75d43ed8d5e132a1dcc833109a204c6f78836802b09a400a43b586f21db2004c079001202c424f413786be37da004c0090b5616741dc83b5026e18a422a4015969a0fb2004c0b1118e002423e80148c570d8c8054015916241ec00a82131c9500562d5859d0c5622c400483b7076a3a5c7448eab07ee22844348015004602cc6258822916300241dd88690c3e2282004c3b5076e106c2d5859d0c563e641f883b7076a083c00388b11f623a5c74486b30d5e1aa42e38e711d5e002c88a80089f9708c47254fb18b56167431588b11d653e660588483118d0ef629b83bd069a0d041a38645003a008c064828704f2081c1d04f9586f218fc0608d109f1f02c4463447d88ee11f44504f1786ee3e62777c3611e3522c6437861f116134261b88396993f0d846844bdf98f63f2c0f643c786ba0f1a322c5ab0b4a327c32241fd850a2f7a09bc5ab0b3a0ed40fe8629026d3bae1b183a0993f02c446387eb8fd6327c4248ebb8a0222fa75bc3131ee910ce219858e993f01e464f4ead87023ab2248c48b09213ab63738eea9d531e543e044d38a56134a74ec38d04fd3a4e2a381b30f753a3e2aa84d28f170e140a4878a9d1b19ec85a4273853a09ca745c4791d7539a624e8d929caf12746ca41cb835a072a71ac38d2001385e1c690ea9bef0dfc78b4de9863e45526c2d1850f361c8a697c38721c11f9619087e49a5b120c2bd4d29891a15ea3f2c115218d1e5e2b18e5688671aa486b41698c3e30f2058c0b107de02c489e81690832126a058c169077602c420c88a6874b1e5c3f240b19946233431c83b50b561694322859d002a008c31388b108f23ab4745843318de2c5405841698776229c1d283b7076a106c44d8497105a11d40b488cd06e622c420f86391a2202e40608451071221da0b4c169003a008c2a9857f10c620342c781b118ea35a21d2c3250b3a16bc375856f06fe16141d2854f06be19f435e4c9f8776229a626c56b09e12fce1bf8c4c97cb38fc6df8231189d0c6618c8fd497bf0df45ef43bb97ca0fe469683bb193e0ed41098e30877734a41da8bf31a5a2f941fe8be707763e3a5f9c01507e2007403d815d17ca34b469483b50426085410782090d5e1aa46978bd317e534be7058dbd1c6a38dc16a82a31d392f961f88d291a5a0ed41db8be517e60ed469683b7193e084c7174d2d9a5a0ffc20183f51a520fc41db821317de2fcc74a4d2d9a520fd41ff83f1076e38ec5e08bf29a530edc1da917d042634a41fa83fd1d1d34a61db83b51d0a100c7524d1f8ade33f62a98584993f0edc1da8c9f1d02101473f4c9f87fa0fe47434c578d4a163a60bc38920013056295819697e70eec24f47eb8ae21faa5eecec7225a1f025ebc6391b290eee1dc83bb0afa15fc29f4b83871206923f5c3b7077641f2396c097193d14a6396852882d31b0c2b68efe8007060c0b480028827171401a87eb082505de0bb914696bf05b417e4b5d96ba33f426e8d8e96bb136c26c8d02968f2d1c65e84b719852d1e25d84b91b092bf62fb86b895d320045b54a998ca2305250fc3e309dd26e62c186ec926f2fcc26c8c16924f2f0426c8bce8f73015c7f3477d8ca22fca3b2cc83034d01365ae865116bd002626c8009009917ce02b87b884d71b1c361826b0be51d8e38c87088d5b1bd46f388e1126e06b447a4671880a0fe45f746558d8e1b0c81742e78d8a1b0c2fb82e70d45188660b86510015175e31c8a9889ef0fa43288bdc87d31b1c3619088849f0ff45ea41ef8b7e093c0f786210416100c5df424f869a082c32a81ef07e200ec2eb84f7041a13b4310820f068210145e1906f07d2093c7ca81e28cab082c0f7862107fa2f02327c3fd08062f92310c20f04162f120f7c20f041607bc5e245d5881e1d0a2dfc537068e06920f7c201041608340f78654885f2e0c02b8b76877b0d1c0d341ef8c9a0d1c1a58bab177a17841238b690b7e1f4479d81ef05d62f3c16a8fd70ece) (ReplayFast.packedGroup 6 0x2e8c0fb844e85cf00140e8853b0a7a07bc29b853107e609ac0ba8163048e093c2fe834106960b9c33f84ef1586437c35c42e7800a07440f78175048e093c0e286c706820d2c5d385f70de20b14563426b83de135c26c84db174e0b9c5b341d1801205d40b18005048e093c0e281ef0d8e1b141a085370d860d2c29d85bd04d6174c60985b30586176c2fb860109de1f447b782ff15922b0c0e881f900622abc3418b6285ff00240ba8005049e1b1436381c5048e09ac2e985b3182614ec29b85f709de0bfc2d28bd505422d5a17fc4b917c109ae004816302ea001412381c50bfa1b1c362826b0b9e2bf42d9426b82ea058c2de8005049e17f41358bdb17e230442ef844305461f443e78f6f1f7e1ae40e8880100022dbc1f084d705cd09ae004817502c616f40028247049e071429b834704d6175c2bc85df0886011c3e887cf1ede3efc0e7880105fe2cfc5b5806720390bfe1518b7100ce16aa135c1ef06960d040ba82c5049e2b1a123c24f000a058c0ba824704d60bfc1df8205177d0efe1df8bd50bbe16f4221850f0fa21f3c5a9834d1f7e2ba21dfcc8d0b7a0fa45fa83bf0fa241cc3528bf6877f0f041df8b5687d30f042de84430fa20efc1028b50877f14dc1a381a5069b038c0b9803908b10bfe0f78205172909ae6908004849f00140b1824f02c600141fe84051a422fb48378bf10efa09ac5e0424f9a42193a115c2f5233d013664c84f0800b058c0ba82470d860d3400285bd0b7e1744352804d176a2eb45a585dd18f205b428787351ede0efc5d78f630fa20e3c01e85d30c021bb481983fd0aee12d45d885e90a1901362df85d1068200142f0804d16a60bfc018803d0c8a174c7dd903302ba0e6c1158405049e13dc2e1422b896a16f4363853d0a6e0d1c63d81a70fa21f4c7b78f63037e144c1158577232a0f5e77380ba809b0d2c1a385bf0ba21a9417580050b7a0f5c2098b630bd600f47dd85f3080a0ff45ac8b5720de0fa402645f3868e17cc5ab900118c917ae5aa840315cd104e16a86a516c50f5e2f085bd18f205b4150850f0e6a3dbc7c387d105fa31ec16a840507fa1a945fb8c0317d241bc1f4862085ff2d4c2878bd2800b07bc5c985e1172e14f429b85310d8614ec2098b670ba22d240b6850f173200f432285d3085a40cc25a86a516ea2e9c16a82ff0e7e1c243b3905507e60004002804f168a320c5d1865117423ff48378b3d000e034436d42ff9f0e3d8c17f838f0dda15dc1eb850d07e617a626b8400882717840f782d300a618d45cc8c131692412c35284dd174d0d360b1817503de14f429b85310a76208c1a68b971726104c2bc85d116ce0b4c0298635210a2e6420283fd000e0fcc1f4906f174619445d0441383de2e5c5c9841316ce059c1698fc8882707bc5d2834b06820b142fe853d0a6e14c429d85d1099e2d2425d8ac107fa1ae427683f2869b05d40b185fd0b7e17442bc86b909da058c0ba85bf03de0d2c1a082c5158e07bc1a58341058a0d34298853b0c9e10141fe803d17da2fd47dd906f02e62fc4267864516ae112c25d8b4104a23e220b1c1630426104a2ebcbf505462f52209c24702ea058c2df805b0d5e14c429d84130b9600f481985ab099d104e35486af0bae07bc5ca8bcd179e2efc32e84128baf1abc0f78bbd172a0a8c5e6457983de15e45cb8ba5054a2d222bccb6105460a9c5a944b983de2e9c1508b6282c72f140ba84b902c608140f78b9f17b22ecc7dd8011007200f45ad8be7054200cc39787350c9a3efc7c38579228e175c60682d516bd175e26b84ed17de0fd42f4457997660d1c1a582cf05d61d9c2768bee82c707bc5cf817517b2091c1a0834b16da058c14f82c50586304c5f382050b8e00d45d9805303a21cbc3268fd70d4a30320b1cb6d097207bc5cf817517b2058c15182a118162d6c609803917ce08145d9807b00be2fbc1fa8f3282c712e40ba820516da2f641a3834b05d22ecc169898f02c62e1a25cc17509722ff40f78b9f17b20d0429b83470a620d2c5c385bf02e60b0c5ad8583054215e4562867109da30341028bb305d60b5455944b983de2e7c5ec8341069617ac1f48c090bae12e416282c3182605cc1028be716da2ecc2e380350bc63bb437d45d783de2e7c5ec8537068e0a847588b5a89732e1c1a085310d8614ec2df817316b6065c2eb8be7099a12e431c8ad68bd72fbc5c381ef173e2f641a08531069614ec2df817305862d6c0cb82a10bae2f9c26683f509722b022ebcb5b03de2e7c1a68341007a41bc3228c0708962d0c1288183046227520bac1750ec916be02f832922b505d60ba8247042216bc1038baa8b5f17842eb85eb0c021f3c2d78fbf0d8e0fa45e08c730bd217bc49345af8bd607941a683470d862f2c13c85ae8bd70ff42018bc1177e0fa48378bcb0ca22f1a2ebc6b1104505d63b282470bae19540ba82110bd51d962eb8211178905d63f58bc5178610143f58bc503de2e542de8bab0bc214dc1a386b10d5618045e68bcf0fa21f3c7b7864d1fea31645a88b6901c605d402d87890eca2f02411c1ef0b7a16e45d246558caa175c41185eb1789208e12387eb8a6e14c4361839f13711916298853b19b1175e35982468b5f18f42eb45a589b22c72123c24704222f42123cbd10b4a091c1098c0f0b5e0ff42018bfb17d637ec8378a991831))) (q (q (ReplayFast.packedGroup 6 0xab40db8896855b135437282ad112d135626a856f0aa633241178013004a16c46578587025a3bd4259819706820da47cd853e89ab08bc2c0881109aa20f2408c1b70356214a2c0c56f195e08bc0128013024e204445a8581198d2046117884489ab06c441842ad91024714464425784261af2117c22f10d20ca441485ad0b4e167c0098dc110ca2204446887506a60bd4147836f07261dc43b9875b04ae217c2a98ed31e9e0da475f83d9116a065c464864701e218ec15684b71ccd095e43a81c5003600840be81b116fe35343b48257019231fa125c5ad0b3e3b4c1b48627049508be43483290b5a167c31484d51b822bfc0e1888110d622341b782f5051e38946dd839317722eec1178fc28f0707140e181391ad235646a58d370d5e1aa46b2906d1acd1356434884f10520a2c40886e500f2001457f81c7039215bc6e0838910460d3c80081a501720dac8458553162a065423a808f01aa1c2c3878ee10eee13541b983930f0621be17a888c89ab220c26a888f06de0e4a408c2130652167c2d8881090d3213c44b4865850645ac03c88638dca3d0a427c3290b3e16c437587d70426204635e905d0cf91e0e8d388828e73153c75f472f8026006c81d91a48cab1b9474e44078b4e006c20345c18626182435c458181ee03e442744ed892e160226ac89d05ea223a1ddc14f09a90bae4048df085870d6c0d691be83e313bc278867f0266380a070c57101c107b60f682f705ea20f20f6c83905f221ea094c013004a07240e182c5058619ec09441bf892e1622000c5bd000231ea09cc1c50026006c0e481c300420b3c0df831303da19b41c282e905d60b142d282c906be02bc0b98c2f186201ec2e283f11866084c1458c3b04aa17845ef400183e21f44000813885d722040098021038606fc18981ed0b8202bc276838503920714175866d01660eec31a90af0d32011e023916a8c6b125c58a43bb870a19b400d8021019243ac40684510a6e0eec37690ae8b8330bc1518c3489db0c4c2e04383815e30d20f6c38503d90afe0098021015e204405941ed83da0c4c0df81c50026071c0e48021059e0bac1748383015e2cec1a78c35038630bc00986a7187610bc61082bf02e61d22217c2a118f205b43c14383838a0c4c0e482e905d606fc2cf8013038e006c2d88021059e1a9c1c184f7069e19f42ab84ed032a02cc2e081c503860fc41e28635085e353469a8cb70782353a31acd711a8236041e08cc08b8307140e480130036424403d442f8bc212d41f883c5085e35ac69d80cf197913b625a81c50026006c0c68173099230c461d807b186e17841f8842f9eca18d21c1c1c50026006c0e180210a620d045ba8b77170e065c87a85bd0bc205cc216807b07e207c4798842f08162e020f6cd650042004c189801b037e310405785a5171a0eec6bb828b038635145c681c703920e0c1a7818d19860a8444041cf901a006c01080c8837f06fc32a85ad0b3e070c31483131e4506fe1898385039e071432a8d4d038634e42d6859f03920b3c17582e9037e1cbc32687671ada13b431485c0837f00b47de81bf0b8a35c43538d76839f070c32a8d39038a35342d6859f03920b3c12a83830e720bac0f6873d1ede073c3148d7283db1d9c0f68d6d0bc213b42088d708cab218c43545c190ca0fc42d685a7038a070c16786990c1221c4323863b1b42350c6a98d9d0b82178432a860090c7218c1c281c710d20724437834e9137358443bc2311a6d21be04a885f06ce0d8c422888105f6225a434c5ad0b3e070c5ba862904622e22431c2f3038a072484843bb86f60d8c78a4299851e474a13ec383043e09f41b4834f052e0a641dd80a1014e00a2426c4791bc521261f4880c906f07d47c9458d8b1a241a389c0d90e2615ea419ce8d09d64312416c54f078a3cfc29c84cc90470e2422847eb9b0a3fe23bec56509021d961ee84708e1332cc26d8cde8dd315d470b464f8712193a322c6e50c891b7e1be82871db51b161b1855319261b140cb46dd834e457c1df43b9864a0ee236dc4af02a613ca362c24d0be6418a1ddc21f04ee3c441dd82488d2715b437483810db919c62679077099510d62bd8ea9086919563e887cf1ede19347de800120a9193e2b7845100120692322c5531e4118862b6864a85af0b5c1698e0e8c1f347416a8d148bef0244413406f80ea01bc01445f3810600fc00445eb834e0cec0cc45e98d32426a2ebc0f505f643cc0c245c380ca3d7a2dfc661098619f2129c56b04a500260048c8a8b67002488445ab80123bca2d2c00918b50b2e00482ca8b4300247c24579801244c2289c009127d13de0048cb48973002430744598012460209fc009027d113e00490d4888700248de441380123c221f9c0091a090fa60049106866b002419a43bf8012427a1a5c0091bf90bfe004869285cf002436f426b8012416a127c0091e95091e0048f4c83ef00247ec41d1801216ca014c009005105d67ac85a10855058e0f78be1174e0a8c60d4051807a0f4a023c2870dd900160028d210012091c1278005038a058c2fe817503de1b1c29e86c50a6e14c429d81d107e6177c13582e703ee17dc2d986f10b6a15e422180470f9e3efc40083e116ce014480680e3220e2d120fbc0090a7614f40f785370a620fcc13581c50d8e1b1436184ef163e1ae42e98fcd0b66) (ReplayFast.packedGroup 6 0x8146b3413b878204ec43c8dad09921fec81c82c11da601e4095487987820fc443b8d8f0bbe21e4681880109d31e3c3ea84e890f321e41008d5490f30f0409d80e302e621e46d685b900b60fc443b87891b1d21e62648f6890ef411c20583c11b3d17f60348f7e87830f0417985fd0276304c35c43c19af208446b3413b90ee351c1e08d6707f6367c66282050422355409d8d7887830fec6cf83fd080a363c6cc906f10960f0400548778416359a0cec0c9033a42621fdc2131acd033e2f085bd1ace016443c8d8f07f621dc03c82111af23ccc0678d03198a038c3c44877807a359c03d82111af2178479980cf10ed21e601e8d6700b217842de840b00f608446bc8405019e3b6443bccc502e6340a1e0c6511b510d362dd8211041608146bc8d471aaa3b641e08c771a0633141a687d090e3181c8dd486f802200340ad4867a29246e20a7c571029d216e7e58c508bef12142fb43b986fa0ee22d7c40f0b5d1a8617b910e829f053c35048538d3221c21ddc31507751b6e2b986da90a306b48b8440d86ae10322f4c6e50bd117e631185f89097103c7be425b83de2e52017c25b005d210e8af8f0287e731241f9425f86b2097a420c6531cf503961a980e4866b0c2419a483b86f239f2413c5751f690ade0f782b6863b0c8464841cd863a073213fc3810dce09fa3d1d11d1eed1d5e1b885150a3211bc3ab87a3065a42fa40ac815025206d44134837838e07243618381069d20d61c5834e84df18f46d5400184de36ac1bf826f06760e3437680010db304a444b400184ae154c0cb831f053e070c6a181c51aa607246ba82c50d5e1a946ce8da905aa00041f884031826360a137c26f0db2473a40fc893063e095a137cd690b5a169c137864890331534827481790a6011a408c7250f7e1672407c36f0ac23e8a3c3c54706ae42aa3c1c85b037a3e72337c3572225189e24291728bef030474945d78a8e3f6a2eac35b1ff11606765913a880f0d5c2eb43b590e618ec44e4301892a0c021c8c5471d8d0e0e461812987220ed41c1885f071e08bc094833b080e06b41ab85d50dca16022eac27f0b01101e1da884487230ed442f866f0bee0bcc42f8357071e08bc184888d06de0e441c7822f076a0e0c42f87730e4a17542a7867b1a1e094c2038fe48bef0e0c42f83570d2e16041da866f10bd175645a917110890ed61da8383071e16b42d381c5045e0c841dd86552002052c1c4864710ea2324446863b1aea34041698d528b033b5c464456d838e07245c5834e876b0e3c117832110be06c41c1856b0b4e070c800814b200e0cec1c48343076a1a9427a84f30a5a17547f243b5870615ac1c785ad0b3e16142a888110b1a189c1458e588707217c3c1838f045e0e0c2b6836507690c1618288368adb0e0c435856d10be1b942f4888d06de173489988ac87070e3c117838305e617dc0948365119222ec422886b0ace0ab417c888d0b0219fc1b990b30d9d17de45d81c3071e08bc86288b509f601e4451438390be0e0c2fb8783836220a22fbc38f045e0c842d385b11b821a8c6bc888d11761a0c4644383871e08bc42f85a70b6217dc35183090cde0e3c117812906ca21ac42f838f045e04a41b2801300420e0c04a88288cdf06b40d8880e8bef0e3c117885f06ae006c012858102b619bc0d685f7109620ec420838919a2135441a466f871e08bc012801b0b02056c44688bb1192211434191608bef15bc0d24581838a0c242c082ee85d30bec16ccf9f07310b5e0de859c854f355c6d7413d8b3e0714009801b0392070c010866f02ba0ca48d28609054e0a7c862903305b216941a182c902e60ba42fb82d70d523f4409e8dcd1cba323471c45f780260084057885110ee20648a7886685b307140e186af0d4e38446e68e2d1cbe38e416a85c7006a1e1a153c0470cde0ca48d28609038a072411782d9054e1abc42142d98d5204f46b485f7037a207a153c047045e19bc19491a5038a0a9c0b982ef05ae206444581bd0f050a9e023822f0cde0ca48d2860903860b6437688710b8a0a9c437887f037a205a153c1c31c52336c6dd82a7110121de40c81b110a10b6616c86b690d307140e486af0d4e210e6b48e111c5a17dc72f81bd05aa424440c48398d5e1ac48d245c59a6e35946b38cb90b8a197425d82a7227e3fd23f4c1c319b638a46ac8dbb02d60a9c41c472f913621dc61e466f8cde0c7c397466f90f2210c25a88690e5e004c00d81c31ad2359469b86ab0d6617146b38d5f0cba01ec33783f10fd2425a43bc8771865210e023822f108521e6023822f1186211428388b490e307140e48387200521a63978047045e1ac46b4884390d2210c41348698376211238dc0f90e35183e2b186d0830b02540c24215842a106a1dac6c3071a3c5216cc1c31fa204f443e8cfb1b9907b60f68879110a0bec41d42d7876a0b5c3078d1685af0b6416b8e08876b38ac16b8d1c808f0dfc192886b07420d441af8363075222048d2885f02fa07140e486eb0dce1aa446188c92006158c446828f076a011c43a4853838e07241b0834e84af08bc2cf85b110a619f4375832504ae0ea2432c325215d214e117884f8ade333a418c6eb214120462d6859f038e070c8d6862704a116060e2801b004a07248a9815a845f08bc41444d59daa3f02156c897035a217a117c22f108a)) (q (ReplayFast.packedGroup 6 0x193e0e3902c8c8f1bb404845c586c60dfc1a145b385ce422a2d8c37f027a374a120c137048116ae17588c486631fb46c842eb85d622f419885c50c8e16ac7a188a88b5713ec2d943318b6616ac327817d0a9613ec2b386bf089e1e9419885b30c8e093409985b109fa22246e0883e8c9f193c19845ab86620bac40e86bf0b5616cc1d783b102fa152c2b4844f0f3a207a2d5c3310dd616aa2d9c8210e2a16cc44f87391121208642788b68b670cc42d986eb0ade0cd46578856903f18e4234481d866a21622d9c3310ade1afc17586eb1ffe333c8508475116615444128567115615341d683b3076205f404b85b285d715ac17585530b0a171637583318e2a2262175c71505d60cc432a889e86630bac13f88ca85d715ac40e881f05d605f419885c510a90bae31c85690d7e0ebc1d8844f05d61e741b68f0f08e5207e430854d115d20762b58715103e207481888870caa227c1bb86d8903f1544793481b901a320c4134817839200a41e884cc902b001429f47a98f52138238ac8150c8e218c38a48158c8e208423f8863105e175e2b483af0762175a1c1c3691ea602840cb80a707051fee24d8b148fd3307c278869b0e851c767f088430ca61c723c1c03d00be01ea2e2c3af076211e42b485c51be11c5638a88ca8d8b1b942c742eb8d7e0ecc1d8856905d5191e323882a81cb04d407246478d8a1c543c18497115e1b143c184750c8e232c32288608f4f154c1b48f53076a065a3c1c783162a21823c1c78310551e4e1e690408f071b143c18ca3115d1e0e24786468e5b0a44774471586e61b666f8879f0db11bc6078808f17351b16362882a8dbb11e468846c58d8a3ffc44c46d98ad20ebc1d8863920d51b1623a84970d8a226445783ad075e0ec4831864f0172153404b84370f261e6c235856911951b1644c8497115e3ad43198475075a0ebc1d8864f0a9a025c21b87930f3611b405c90628c9f0cd44304647875a0ec4206854d0e5917ce31c84871a21175e8d385c58c7236e22d9c941086d16c61d983af0d061382276c55109d916b62a88f5485d71c5417545ab88ea16222d3c5731bc916861af8fce8b3f03041b88485037a15843ab8fa30b3a0cb477287bc8adb093c0d444f7815e260a25cc0af0a323e521fdc3fb08fb1e9c2ea44598e063b02227c3b107661bba221c2831929104e2b782e703490fee2a2847c862f0d5485541278052049c09680a1062d0fce24a85d687d30fa41f9896701fa26da1f9c0f501f2286a1f4c9f5132603dc560400180021fea1e0c00107f50efe00083c0876b00042f9406f800201ba1c1c0010c9d09f6000827c86970004424434380021b7219ac0010d8900260008008864700042d94301800216aa165c00105950bfe00084b885cf000422c413f800204fa15fc001089d0ab6000844284d70004209425780020fca127c00107d1092e0008334848f00041df422f80020bfa0f6c00105cd0746000826a8393000412741c78002091a0e2c0010695070e00086f082c700040e84029800200a209ec52b034904a67f086ec804b0d4c85540138d2e435a000c0250002004a012c0250025011e1bc89e0804b009444b40018002092c09e40258002092c02340138002058c0098b7b06fe205a009c89702c600040098d690002072441c91770279004e0b181290db2000400980250386049c0e288390dda214c0f687e90d5617120e2c0011ad104a60e28129112d071644b8001038a070c194821702c6072409e8d371ab221a46b282e1054622020b1c163038e0c940b181c70002011c1b0900a838f00040e281c3055a3e7440d883d112615bc0e3821704ae073c35786a7212645ac1da41cf86863ac416441c79f3a207a0b1c815071e0c8a09ccf9f072d04a612b8f5b025102be1bc8300804312146cd401b86ca114a000c829015e225c00081630716006c42f838303620d5c2a38495101a15d413886e30ac21a647d1836f1119006e057889700021b0c0b1838b105216b42cf8013038e006c0e1802109ee3c54440835106d218a443581cf118606f409c888d06de0a3c17a83930ee61de411787a1057e1ac419488450a02142c28385611176228c45a90a3231e22b215fcd731a722df45bf8cd4839f000436181630716071c010801b0026073a117cb8f1a922e4466a8da4839f13dc12b4163839e000605788290b5a169c2cf85b10392232415f828310ea191c31d8163171636ac00085a1045e1bb20b1c163112d0c8e0948782857f02bc44b882919ea225c4648ed702c706f40db88c3070621147ad822e815f20a443b88c3092a0a2443580af106e20341b180b91d26217a057c82910ee230c144828706fe058c2b6839d06c602ba0b1c5a70b3e07142d881c9036606e442f884506c60afc19190a51bd6424441b8f150cfa220445d86a3111a2324341816290ef1bac09b82568adb23242d685a710ea191c31d80010ad902be42f8013004221ac0578095188521ce40680b90e650ed62d685a70c9221cc00d80210b1e0ed40648cb0857f0d9c08a82bf1e3d1fee25c83fa89932cb47fc8a3487f7155c1238ee28783031c062802908b20aa20cec03b042d033e1fd8d9f019e361c201819c869b30540d2419d87f6367c6b380cf069a361a09dc0610339033e06783fb1b3d033e09d8d47078210546cc88771b1e118c64080cf1aaa) (ReplayFast.packedGroup 6 0x3b4c518854706ae42ac59b85611f460dbc4158af290a72cd44ab8b0f0f3e2a9a424c06112ae2ca44228b35161e06f42a2879f154e21245188811081921263a9832306662cda3b7c59b0edd211e2a8857d092e20520f3c08903ce14fa422c36105123c6a418c551106120fe191807510c520f619d911c906f046c0bd482d8e2a14cc0838d3c9057052434c8eb68ea70da43a9475786c63bc43ab9010905310dc79c482188f60a7237cc5591e72374c083806d086d0c661428318848f1be412347f58ab23ce43908dd30146041c09f87148fdb0d843b5c2851e35149e2938c868b330dfc3738575051a163c829907f21d644742cc8613001e02ec03c90331f211d5e295902a88f7168c2d4811f8c92435a080c113014e408a030c7ed161e255c0e589cb08f6018408f81010172208a080c47b0eae3b5c59b876b0bd22c7457987f505f20dbc080475786ae0d545188ed314e911ee0db8821161d018623d8aa700c20dc41c7811f1396072c4ab80c1090e18f43ab882914620d5c1cb87730eee1c9438788511c02061c3fa8b1d165e023c078882c90533b4c86e447b954e255c03080c10c7a11ec59b85691dae0cb4023447b8dca072a030cb0f0396018408fc9cb12ae1fb458781b71652072c08f8a3122a20dcc1b78b370bd22bca08fc9570396272c59487ed161e20a455381b70706208c53a811f0172026456c847b05f61c42414c1b7104e1b6459b4827a2ea28c41b8880d1fc21e9c53a80991df245e43bb47ed9396072c4ab87ed104306ac19a8a3082d302d42c581688fdb272c0e583350fda28c240fc15b1082038c3fb41058ad204122cac21f050643221c1c5530705091e12385948f93091c3e446f9848e1be23e5c2470f95206e11082e68b0f0da422740618dd615442b79063049a01842c380c9092e003c03d47ed8ade1bac09b8caf0256331c07a80f715a11dae2a884971be90ebe14483ae860b0d9c22741cb83962cd214cc3750531090612791a08397255c0e589cb04822c3c3b58b37071a1b0c24a81b70ac21e7c55387ed0af60c143e3835306aa1c0c56c8a751d823bec57947ed92ae090458781cb0f3e2a9c2b089cb0ed62cdc0db84950a32150c2a28b2f16521fb43b8879b0a162c7440680b9018e031423781c70c66465c85847ed961e272c1cc82fb21722b62182c57b1f461f1c1b7870315e60e6434c82fb060a2b623cfc63d0b3d1dae0db83331dae150c2a2835306aa2cbc5948ad9216e29d20e5c24112ae1bd44e58b0f1462151c1ab84952156072c59b8ad90d8615d41c68fe1101a457c05c8e9314ea0d943b58aa7043e0314125886f0a251dae24a854706ae15841c0424184822cd236cc2430f3e368a34acf390f623fec05182e70e29024e885809302e20a721d1c6e7026d09063b58241139615d4373828d0b1e1a54320850b1fda2c7417f886484831dac373824107461b644ab476b92ae272c0dc8b3709722a9c1dc876a8eeb42e47f6476b892a2cdc2b181b907e628c414285470af61efc39284b106362b6225cc48509710fce51883f314e91b665188aa70bee29d22d5c2910ee911ce1c48823034a0504127444f8aa6324c0cb803f0765104e1b9844c823f0d9c64985532152047c1d9902b1082334a1d9c3850826020c22843b18c7e11dc6da43af86f60c2c775439181722132033c0e900cd0e061b88fa280cf019c0ad4333890618e484e4331821e466a18dc31b1fa9091e1c8824706660e02123c247066222641ab83b3072d0e463bc87a10766091c1c885aa87030ecc12385ab0a8e05f42b0844e86630ec41c08575034a0ecc1d786e706620a321d9c473076316ac12383b30762232c2b090510f3a207a239c5ab0ac2091c0da854702fa0ecc1d783b1101a02e43f6858f212618cc34a84730dfe1dac74e86d917f11fb637388988db33d143f6806515291a4634d869102c50eb60a580e085d70dfc2b9882717e5091e17583ad118906360c68121107a0ed412380650b4d06a62b981d10351175e33d90f8886b093c0d343ad90c20eb421a882b116e141c27c8847117a1b641b98836889f113c257c483218510d61d68434886f028c0548028886b232c45b850709f210d442343ad8bae232c2578847086a12bc42383ad115e045c27f88a5233612ac7f0880d028e3ddc390834b20510eb62578847103610dc08b85570759206e6f58899037a20aa21bc55f086b38d445e43ad891615141d683b1086a428c30f87bf10da1e141b490fb086d12be36185570a16140445288bd1042129c07086970ae220a429f84830f26435c2138633095e22ba21ac3ad076215142458434895f151425745d7903622f428088471bd6175c44c481b810e229428583e5108d1e4e2ab815703a2071c3c945bf903613ba257c4af1d8d0f961cd833b2001021e2b990b9094e155c1f28ee3032e13340ca867706760d041e685bf034a021c0e843e58ae6129c0878121107a41840e8802907ca169a41ec573094e155c0d181a70bd607441a3904c9073086c023481f8c72207a41bd0a5113120be2539068905306ec71a8846904f0ed40d248258dce0902410c8bd04fe2262257c7bd0f360ebc1d8856108d104362578153021a36da40fc3af0762120c234481d8ac211aa3d2c39b0e423ddc19e80a31be604fc014833b00b2068238ac389049e06822ebc4830bad))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef43cd85611116179401288ac911740c44d0454187d2045c45a85410ae63c9449884a7231e22344458a1f05fd22d6022811705b616743e38703029a40c450442db916e01142a3859d0f7e1c9476180f1081a1ef43cd8ee10ae615841f4811705b6052c2f288b5094e33c48cd867f0f2e2b3a45ac5470b3a1efc39287bd1dc2469c45645e5901a02e445a42db8a8e16743e3870306ae40c455a82db1335108e26b86c90d2e203486b80cf017218cc32e846f08e2108c2f287ca916f045c4fe48b582961a5c86b84f50c660f6c23843e987d224e4241811707d2011449088b520ce15842bd87bf0f8e1c943818ec3029a1c948dc88b7094e22e6834892c916f220c1dd8928916b419c47485610af61f1c381814d21d922ce2a38a169163109c0e888afa382222e34d888a915b2b7459991b9146922ae2b1891a8fd3052c2b987e887d312142bb849f0ae601141f488a31b350fa62428577093e045c02283e911531bb46cd43e99c6a12540958cbf07d2141428589c6914f2c0c55f85d51431229601e8a149147129c37685bf8d2e16fa450c35711ed227e4aa876d12212266486876d128d224e34b86ec856b1a5c15a4889911202940144883a10623cc46f80f5123920d61a9838083ef1b0c10f8834831b11dc4a641278ac2213208bc18d06d207dc2ab8a2b01c2049c08b81450142066a093c0e10d2e15c425384ef00d2155c0918a2b06d20ae4087812685730da40cb4021893a00820fbc1f71c6a06320fbc18d0d2e15c486b81f7056a0e9c0ab8dfb11050ad642484f483ef06341b48fe1074e064c0c686970ae23f84449815706d21a5c36d838d0d86104401c81f7025a0ae41a782b50d71224e1d38883912613ba424d0d719062a52215c613011610aa1ddd0371a420eea0c6c18d1092220c4a9850512891cb6184872c909321240438898913b11dc46e489b91ca141c4aa48999106225e471850712a5117e296845e912714b4768469d86921a720b1c6250c46058a444c8890051173e2a1895281630dcc058445b893e115c703845a87b30f6461585cf21d10ace0f782b29123158c7cb859c911f10a4348460586e60de454043a781420e9a301c6030c0a058a2b6c3890ad9223683285f89117129c17f8691079e24f2444c1f70fb10e9e05381d08457087c1418369074d05361a9822a828b05340a2474d81421d3243ec54310f9221e2a28b2c910b0f6c27a466b80be19aa441ced3008a15dc24a86ed21c922061a2915f03ed21fe2b98389034e06940a9824e90fb1514593487b82c621e632585f8828b0514014487788ee253a42fc1f7069d20fe3cd844c808b15cc818883f06d23b4c42f8389043e069c0d280c503a2029c8ae81931da201142988251069e325c644485f907e217c2b9837f034a054c5f990a510f221dc1448eea87630de41d8487986fe457c1b480c9223a003c093902290ef15cc1bf81a502a6457c8ae81f7223a3cdc8118531057121ae36c89c090bf21ac42f8875927206ec471418d86d2155c768818d032d21b6050808d0a5e3b42435c85f10d306e4432c1bd1365218636c89aa90bf212441f48558ea6401c0a584f50db6307c032852d0052020c768485396021b6454848498ea6401c0a585730652431c02c810700f200a40418ed10a5a13c464c84f28e631cc447b81af11c520fe8098de7107e06f40d9807911de209c2828a10907f379c03c88ef104e20fc0da850511e520fe2828934904f052c2b98de5193233c23fac019001a04b23e4c6391a211e663e487ce80cf019c13b474d814e00a221cc61f08710cc625583308e8f2a548d082e6846f0d5424a85450132187c3a390a30a3e10e43cc87030e9a08da3a3c3550f7e1f1c3a38703046f08dc1978ef8846f026430f82368faf18f44cf46658cca03ac25946938a8a1db22ccc749197511362b080c10c7a21321a6c389043e0da43a982330e2a093c09f9167034d08ce0a08107069901861f9859914ea01842268a310fea2c3c1198b370d262a9c14387d68d270d740be863b06f2086c35f837f20c6370405c8af3190e0a3c56c835f1e6908ce4ab80610b3229d41f9844d14621fd45878827012a44a47a38ad90d2619fc75a8633049a3704099823315e51fd62cc8a75089a28c41ae8957036221544ab80610b3229d41f9844d14621fd4413c83f154d1fd60d883c7109111361f983350b3229d403083f31eb62b645878dc115e60dbc17a8645089a2cda3abc61f0cb10fce59a859912ae214c59b85630eae28c40d983f28eaf255c030859914ea2cd44298b371bde2a9c2b18495104e1fd459487570c72187c57983771ba1214e59a8957092a166453a8853146221662a381b310af44a43dd485380c23ab4413c59914ea2c3c1aa8b3512ae06f40308855166a29d44138feb1461209e59a8b0f0f3e2a9c1aa81bd0aea3bc41918af30ac21c841b7823d0a8a2ca22ccc0610b32209c1b0837f1e69209e587859912ae209c42b8853166e0e0c1588a3090af06c41c18a3090a7018441f8598904f2c3c2cc8957154e209c59b8853146206c41ab88559dae2cda429ced30db22ca2413cfe1101a1e9c51881b1104e212689e8b2883130d6c0c4459990a616641428eef00c1166659a895700c221244298ed3146206cc2a38495154e1db42cc8b3690a7212459a8957092a01845878853037a) (ReplayFast.packedGroup 6 0x108c1e388330372257242ec9d310672fcc3fcc0b907611e0e4b181b311a91db64b687178366238a12ed0a701360972349c63f1b291a46246889c888b0de435f8444878f0f1c34884230e2e1a4a360c6c114851a4621185770906127413f86908e2f0f1c3b68117090618e478b87168edb158c21183790c7e1b4440386ff07b214645f980b9090611ba38bd03115051a4e13f8a9c878f11dc2a28423078e1a4c30f827f22062ab2349c3c7004228f21e3c4230d2609fc35a89d3078e15cc51a85c51f8d1ad613f802114f51a76591850b13a51a6e3de879b024d1a46325863d1b291a2e30f897c888f0d545334407890a111a1fdc1b307f50af60d68406804b0d6c01242b3857a0aca2d0c37b0b4102c60dd80b0808b0d4c022462580420182303c40b0f05110e10f844283e30ddc0f8423d837a08f2017c6bf005d17e60d891508bcb00c438b45bf86e20dcc48b45b5804224022cfc48510ed156e24288dc8a770be429d4541813623f229dc357233d141607b8ab889ef07440d244f38a0e2c22266c9b3037221d2248c1d10345108e2488021084512b64a7863b121d12464348485004215dc145916c88d725fc7608a56888f11dc499442b8d62335a211c577093a0a2c241842282af055c6fd403b842e00ec03d44238b16163472543e38d5613ca1ecc4830ed909f6333885e83fb0a8c8ab41fb850a07f40fd827c879b1b2c0ac827505dd09a625382db04d201ea046c22101190b6e01e8039099909a602d805f1bc9007e00f801102e206a2128c0c1107509162cb87f88043404c01041df80d6403c27a41d58a8a270209dc53b23a20d3a08bc545153502ae110886c808b0d6c50b4025851e03d4122402183aa24e401282510041009609d82db1ef207540128117008a02ac833893b090618e478b872d124902ae01082db004a075410f910506ca15cc1c4887f182e069c0ef80ab079a26a412486230c4a058c13882690d220f8a16dc1d5127215dc0228117004a075409d82db1d3a3c9432585f907b2192c2358dab0a0e2a3431d8b0a87b3111c21142db827610aa010c045027615dc010413b87b204ec012857705b61bb21ecc1d507b224e2235c4f7136904ee09d81d5127104ee09d83d904a3094401243d9890a15dc08b86ed1e4a011440680b917b904ee2bb86ed08d600942bb813b0d2e1b0c0128365022e15dc24e83d888d738d40ea80250aee04ec4d441d583aa11aa1e6c3651df9075601283cd03aa0e24800849087c7180c1f185fa88d710ac3458025079a119c10f880d10fe09c4895441b8aee120c8c943cd879a00942bb846b0836108c43c84468923094444b446b9c6a106e01283cd04a2075444b43cd804a106c08b81d520ce01142358833079911ae03c841a879b124471a83cc883710ac20d86970cfe045c0ea9067004a01142bb813b090622ac44d441b883610ae0228577093a120c6cd441b804a15dc20d813b82761bb220dc46b022e0754833802506ca01142bb849d09062e141ec833311350f662b9880d1fc2435c503842b0ab60f6429f84e50c12106a235c573004a0754235885d094e0a9c33d84ef1eda1ad2235c5730aee228c42e44478642224c34886790c0e1af2211cc1f095a052c27a83210dda1adc35d86790bda21ea1e6c89f0a0a2262153c4a709de01a467842518ae619ec253918f2092155449e87b3000a12fc44688b083ab009412880450aee075416d86ed054e008216dc3890ae6129c361880d224a093c2df83cd088d075601282510e5a045c022857702762a2c37682a703aa0d5c7d08045022e0094128857702761bb415389310b390a9e012867b008a15dc8c78485232507564988495146a158c16d857a827715cc33d84a706ca1b0c0708697101a0e3486b84ef0be204ec88e8ff30d3a0752128c251090a151c022859d0f821c3c15383890ae601142a081a6854f011412885470ac20d5c012872d054e2a2c11e42a78a8e16743e387030f7e1c943de879b0ac212141ab86970bca435c31982a710a20e5c2cf836f13010a9e1cb859f06de2a12128c02506ca11ac1c4821f21de15cc2118117008a15dc3968f250b3a1f1c381887f034e077c055824904a209a413881630732119c34d82f30dda0a9c504446b822e1e7c4f74423822e3f14022859d0f7a1e6c2b08485004a045c2bb849d08d6108c454454181720362211d105101a119c13a82bf1aa216d433c81c10846365a235c59d0f7a1e6c235879f066627c216dc7bd1dc20b6a235c5610d2e203486b80b90f3e18cc8c289ea85b728d440989ee804b009416d893887d3158420f847708d50b6e2a083e9094e045c0129067008a41a416d87c70e0605344964541804a24821f4c3e9008a045c01288f70a821efc3e387250e0646e40a690311251150608b8025008a10368338ec687d3009408b88e9008a158483382db0f7a1efc3cd87251d86220c24183330bca248a16dc0451d8d00961f48541094e0b6c0128117008a12142b0840d0a8e16743de87bf1dc21e6c39285d521ce12c4078919d1356307c33f90690bca2b7c76788a68a83011401282db081a151c2ce87bf0e4a46e4584440d822e009450b42db957a009624282db07d2045c02285410a8e16743df87c70e4a1c0c2068ec3029a03c401284a7233a41a457540258a8e16743df87250f8e1c0c0a684b12372)) (q (ReplayFast.packedGroup 6 0x3fac4f7431d86e21dec3f48f0b072e1de43d0879f081907861b28321070a0a443c581e1221608ba14ac3210cf60c746f086bd0d6e0a548d947fd822a3c7c85480a7014214ac09f91b103451fa66248f1f19362032091c1230f4f06ec0de88e28f2b3b5c4c641238246238c091879f13151d461b98e048247048c49083bd8f3e29fa091c795122a0aac09c83710aee1d441cb87790f420ef447b83090246173c76343bd8ea20e5c3b98725120e0ef4337850112a603c4030867b22f51e5615587950f3e125451e87a70a02141c030812315451e9e42c89ee8f2b0aac3bdc577071e46323b2c59d125d1a6e0dd81bd11a91a1e4d289d10d062722321c57108ce1a5c32182a7000119f62aa88168c6f3fcc2cb8f2c8287050c87f40ef867a03ba30dc2ff0b8118361b5834e8b6b317c813867c8a53177432e905f0ffa1a1a248c5730921111622288031e09089e11387fe888f11fc3b242c38a9a0b0a12ec1ad04b910863f49006870f1afc2528cf70fe104661b9877a817b0e1c05e410982120464014421d884218dc30d821d0c1908fe4e78447138208fc29488e320c602e481889a7083e16d2294c65513a508fe4e0884f0d361bac09b833500c2159c35f88e3138e25b44cd84a502fa025c294823e8d370cd437581370ade0dfc8af824d20c6238c4e389d312da266c2a48eb50c2a025c329823f0e5231d43ca8c9f0d163a2a223c9c113661a6c4e7844710ba1e9c419838913151e9e4068fe10f4e213242ec2550b22274c36c88e2906715bc22881a50f4e217441945918ade3f841c685e90caa164242ec37308f218e422880b91b691b7620f86390db921364b681b111c5111e4e7869b138226cc34588e3091e06c44b684471d72274a223c5e9088d20ce47281b112dd206e1ee8d1889ef15cc27b480fa06226023f5c965135a03f44c846b58be2348413d42af8c960aba34dc9cf0d6a1a6a38ec71d0132025c4af471d919e026c46846b58dd61ad2195c32b0fd51ad647189c1066a418c09b896d0172266c04b908f1d92175234dc69b139e17a44d989a706de270447185f9088e25b21a1c3690685111e372858f0caa154c22341f786d207da34dc9d30d36273c4d989c10d6a3e2c4be46b591c60e0c36c898a8d37274c4d982b112d9111e2ba838d0d861c72184c501039508ae0fb829704550b1616289f701f22882162c0f501ee2b2a159c365070a0c241488e1d1dba0b1488581e1056608bc22342998cf61af2110c575071a445c4064135826a0a6200dc2210036194a317c50112ad110e1aa8353149508ae115824f0885132e1b88aac88d70d2419f82c6888f206c5ce440991fa429c476440784560efc22143958a020182155c5010c4908b63178f5c8407192c5eb41398a02049e0308047824e27040938047080e06ec01081390ae2119c34b84470c66120c8188aeb05f20dbc8cf87790f423b1428c88950406129c7274203888e0e543b887790f361e84762851508d104e6093840708d6080c0108447027222541168563165908b6283823d129104e6093840708d604e4101c37306de2bb209cc12708d62cb420381bb024e04e409184090042111c1ca87790f421ddc38787730eb61dc477080470d7e158c3cb86d10cfe18cc101866d15d625345338acd051e12142ce82ab0a3a0ce411680da88d7008c023440985f61ad2203c5cd024e2c02101c5730712129c2ab8ee309de132c36d82a7024210241e0824f0d7208941014139880e049c09c88f100421a6c235903114060dbc2b0848512623e8a09cc127080e11ac81881388be717cc4a744078b9a15dc01080b5024e11ac507893314b202542038ecc827304e41b78aea82730d5c2a381388d83151c19946b585f22ac234dc35506ae27722e6c1271382173409381b91299173609385cd13811a4624a8fdc8b9b09fc0938b2d008e049c1dc84830ac62534498857b0f7e1c943de8ee1004217347ee8a248b9b17343968f05149d17ce7f58a688b9b1b044ee446b835e06e4478442392ee23747ee8968824f049c3488573024e108c2e680470712069c05c846b0aee1274010861f0b16449c72545cd824e15cc0238389034e02e4818841f0b9a269c2da89d28b9b235c472863906ee3442235d031004223442358973083e09fc4bf85b586ee17ca23bc0991871108e2bb849d0042049c211446b91a206f44ba425d8c3e0972093c12704fe11ac0dd81b9127111ae093804708ce18cc40680b90ac21a6c851412788ee049c0dd80470b6a008c2358237004611ac1aa81bb0a8a203c497446b837600842a28f9f08d516d6093854503760cca093c4770ae6011c1c48127034e02e481881b9035e00842bb849d0b6a162c2c68eb307721bb22dac8eb1b6623e2093c483024d008e0ac8022895b3c145264127804215dc2c58f51024d0cbe24e8eb2824f0cbc0108a5d0ae615148c586b5017216743de879b0c72049a197c0210b1615dc2c68e6884bb0d542e6832f04b9108e2c5868b1b250f1e04c861f21a1011e211827f10660f1c0238a9a878f20cc596404790660f1c2118021008e23746f78976808f2fcc05c8563037216d410d84ad008d20ce4198aad10660f1c211848b20622fcc05c884d1b662602426cbf3017240c42b9848b035e21742e285630c72213437f88071e0a141c542485d9b66279a419c42310ba) (ReplayFast.packedGroup 6 0x14cc2694041818e03140208a2b0b4901061b2821f008241c41494067863e011c125867b00cd0a4e1b2821f0712019c06280c7049e144c14981ef2201019e1c481a100ce0b8214dc111008e04e41a480610abe0a6c85c81d28223074c33d829f003615dc163831f059a0442163c2c7053e0a1c00d42c7858e0c7c18d411187361bb4088834a86370a7c00d81d30aee0c6c1cd86ed0b520d2a1cdc41b0c120a6218dc67b0f650b1e14f831b0035095e33c8256853704e40ea857b0f7e1e14211871d0d1640d213ac067069d095e1cd82bf0b1d074e0e980471fd9077627c88de83a7074c14f801b08363fb403b887e83b715d44068d2f04ea02f20e9c31f03ba0a7c00d880d03a609c40098fec83a70a7c00d839b101a03142ba87ad04ae3f841c481db03a60d2c004857905920b1c100833f04f21b5414d82be873719e433a86a50735077614f801b0aee1b7c37641db83ba00e47d741d383b6074a1d1c7bf0e4a1ef477085471f5229546688a7a8693122c2ad40678692019a1cdc2bf21ad06a611287d8821b0e240868fb9049e46840d443098b36165c35141cb8a8e25b2091c6110c51045e24a892c8127150c551401b8246006c0498a7f03962a448528061230e175c18481e10736245408b855f036612542bd87bd1dc22ab46688a888737175c4f74309861227ba0e5ca9103962114184c915214a0184242855f1fba28f20e5cc4913dd02be0b887e88127006c53f8093003602bc4c5891506120aac0dc85770a02072c39689ef0a8e16743de87bf1dc21c9480f8a3f1e0a28da184c35f2172173437440af8746024e00d81231521006e00d8921015e024c00d812306120e6c312842906c2446c7f08141071a15d48af880d0d860884503834f04fa2082214c9f30abe151c0d9849501821c4a1cdc575071a1b0c1b3c75306d208cc778915f21ee220413e8193069e435c62f8c888613024c0578123003600844228abf162212544098309101227cc3d08547036615ea080c101015604fc81f43099da61b6455b40af803602bc490428d8a8e06cc3dd40af815e024c091801b06120e6c85280610aea0e342bb86e7051a163c2f7911d21d6192431b8429096602ec1b344b389f217da1cdca4113e6151c0d9849510ad0c2605780930036048c7568abc85a319a414e40af81260c24852801b00c2157c16880af036627546f789fe815f12144fe85471fba02bc52542d186fe1be41cd852b1ba63cdc3a5817305a10e6e1bf81a5223a05cc811436793fa06cc6218097012a290a184c01b02462afc6f78a408127006c091836706120e6c2ba899106c2024a111c3610aea024e30a8fa50dce0a342ba838d0d86436c111809287370aac184c01b1242006c0918367073615dc25984d7061112ce0e5827f15790c2618489711fd6258a184c57706110e6e4128abc86cf006c3c184b307360d9a2fbc9f9148a17dc48e47b1940e458a3c1c01b0f16048c55e83630b9a3ce42ac87b10146374c2d9c5b30a7b456481f44b38f0606bc0dc88e88737248429e8adc86cf12cc46a401b80360e6c8c3836702460e6c00d8817023a19ec6f448179c6a2c121b3c39b0036461c00d839b024615d41c6911f06ce24e23ddc4950f75006e00d83a307351fe624280c108dd1fa6044802888a702e40d44367942e17dc52e401b873615d41c686c302460c7c4068fe122be08848758171140e022c3f4806102b6006c69784530d320a2c82c83671bce033c26c8d5a8fd300840238f83051609ac6f38faf1ab232e40b689b28737048c3f4839b10661fe44ae88450ff24294030855f092a3f7453d47f98ff20dfc78c90a500c2205c426c4f912a520ce3f48123162e0e6c49c87f9836612e21cdc39b0bae28d442285d706fe42940308f1911ee1fe440bc20b21891fe627c8def13bd175e77b8c491e3e1ff42958c9b23150e6e1cd8a1911da1fe401081e11426280466888070dfe175c1218a0e8baf07845008cd1100e1bfc31f80c109f21df450885d714191fe66f789d887370d9c1cd87e500c213e427f807915f11fa63f481230ff2205c4b289b511b2218446c8ed31bde25d240bc7f9102e14f449c4817962e1fe61af87f913a625b42e688e32172018440b86d909f226f240bd0b91da637bc27c89788ff30d7c09c87f90fff0bac1ca47f98ff214f447b47f982720d7c1ca82eb1469173617585cc8a7b06e425c42eb8ab2374c1758198845314f411447e98fd225746d188090f42238c2a381af1d8d1fa60d984b913a606cc25c85f7055629ea159c67b05651e2e09c899a8ef706d42a3833315591ba637485010a0e2a7a374c98509f2261a35bc54722911a3e0da90c0877b0d5c0da83bc84df15dc376864b04dd16a633d81118956044482445a389f228b21dec547077912ce25c899c877b15843bd431d81821c42091c31d037a245418e81bd0246248208fcfe10282203471a85750d8615643d286e9011614fc25985a30b521a3c08f4123863a06f409183bd0f163c7c77b852b223a0e344ae43bd82460c740da81bd077a1adc3c58367073601e4869478b837a06d447b46b78fca401c3fc88f0877b06f40da8c4911ed0c76091831d1242048c1de831d863a18943fe855f0d6e245447b906706ae1dee24183808d6f07842af879f13de2a241b7840d8a8e0d5c11e431d8ef61fa418e8915147a))) (q (q (ReplayFast.packedGroup 6 0x5cc858404986b6151c2aa81090aee127c2418049000e08cc120819f0106116c0fe8cf31b2e060c63841e78aee00540e98327023604fc1bf81a90bb2006c007807906b60dfc2a382cf0aaa04242bb8005093e120c0249119073a08cc120819f03cd09060d38533209224f407883cf0316023c09142338a8e157c39290c303661c8c7708cd112b906a62bb801503a60c9c08d837f001e151c167855f0212042c0a0813f049e06a40d3808f0a6608cc7c08483048206cc1d1857a8483005408582cf09ae0a4c1db4233802a003c2a3855f209224f407883c509060a1c78d835103161c943df857b036613fc4a241d3801e15dc37682330516074a119c015071208cc0d080c7018a0724139423382120054119836b0aee0b3c08d82408467003c2bb823305161bb40e942c789ae15dc2ec81a5034214cc773893d01760f1422484830b86346c26d8e3a83a7192c6b48e5b036a0d540d9863f1215003e007846a824702ec09187d8823f106c476400f802a047c16784d7021215dc00783270236042c0e98f810525042e38a810b02f50a4e1c485770282422c12781a70a66466c24f8483000e0a1c67082a11c45046e08d83d100ea127c01b8d0c801f0054167810904660dac00782410e2a042c139c32902f509061c48141027e093c3318292801f042400a836b0cee0e240078011001a0f4433e86630d1a18a401b91368467005416784d7032a074e0e98715021612ac82441d387120504845824f209214cc0d3419582360f44268411f821227f208cc1b50299024e27f89da80470d4c08c4015802a024c71a8113023e446c030855f112a20945378b0900462bba08fc4290125044e077811e8127024c089819504662ccc55186d91bde298a049c2410466005408981950df2074c24281bd062212e404983168483065459941d3951a37bc52d41138466065400a8c1700c229bc0778b250132107c24288950226074c4018785087108ce4a9819588460b1c18d84f900c200548039001067640ac29680b92062429430285630a86307c33f86cf10121e840ca82d710a5065648a83b11299044e77882730a56044c01b8194820f192c14586ed204103be39080ef0282090409f40ef87121c540d28107046614cc0774423884607748528b16886b1ef44ae883f1659108e1638109088613e40309007200202e41b6895d037a0e5c3bb870f0b3e035c53d809916590b1e00a855903ba401c8008c1702e20cec0cc82b580b210da139cef1029220b200ac01504e629ba131c6e704c509ce00a89531fd628b2011c36f058d00560ee8015101a042418d814b214a0e3434b8013056a0dac60f82650b6a170409d401584e6429400a8023086a108c14d84ac84f305c4503812f02f509ce13c8015004609cc21a84ad0846151c0848feb0b3a29ac52287bd0f7e0d6c770872519a2061c52880f102920c340bd44ad9fd6296a21ac02312a509e613c8060862312e451c42798abe0054011831104f2108e7f58a708623008c13989031f16255200ac02304e6277c51788f3002a429450883731df21dc43bc8ee10f361e843cb867f0846052c47983891f5602e4242859d0a32221440e4015804628bc47989df14520c44508842311e609cc00a8f250b3900561bf87bd1dc23344502814920223c4c00a4311804628a451788f313be04244fc827306e610d477c8a050ee23b843cb8423029219fc188402384e6150c256802310ce077408490a512323fac5204023895a09cc011801b23721c943df80fd0a8616742df866e804712b413984b309f2008c03044b38a8612cc2b18513237212be39284ae8a270dcc2b1840d02123e2c47d44b38a86042425987250ee61efc269814d0ec9134e08489231fd6292a259d1b91246425452544ad863611ae51a840913c5106e20d8a1886230c447ba4015861a00541774445a3721c943df85431d8d10d66688ed5029910a671a81dc884737bc4f6441b93b237bc4f4440991ee37bc4f7431b982e077208cc2f5023109ce13981b312a609cc0d9831b1c6a13e44ab43b78212248218dc2730366254c0da81b302fa042427c89572062429460b892506aa23f448c844512150b86818806084e728b409290a503bb13e403041bb91d206f44f9412591ee06f450b410d98be09ca084c31b024a0424086813910ca0c6c0928109021a04e4471410d9bce42e414f801b0aee043403083b7037606f40ee41e9895a297a092c12518923c7c77b852b053e006c1c491a8824b0a7c00d82e10cf607a409242e182120a7c00d838920020b821aac35511f206d449d4355836606f450c431b86360d7c1aa85cd0ee90e6e3de8ee119a2269a1aac31b0e62042218dc35f053e3cac00d42e180c2168c0d9884c859b278c0d9890682130a7c084801a85970ddc36e42c9925e1a4450542c786aa08f44a9429b8ac609e61b9840c84033fac50041098712010414d832104ae203406280c702120b24235820f0d721af436a8201041609e212bc67504ad0ade8d58ef685371b7c020857700f21bb420d4293834e089480b41d395de33445994125871244d46ff8434822f102449941118abe24b408b8fdd14a9019e3418377090642ea021c543138d010614f801b03a60a6c0888283008e092c1b2821f0cf60e2403380c5018e010415b8249008628ac16540439fbe04944378043034a) (ReplayFast.packedGroup 6 0x3f840a0857522be20343618221140e0d3c13e847b02310a364128015003625f44c5896d11c605f410d8359051a1a4480f80b90a42157c3918a95139633340ac89a685bb00544c542d7a2460c8a168c43703310b367538a588593157c2b189cc845f0c5411786ba858f44bc05d42afa25e210a14ec0c10fad0a4e060821b0a4e148a139c7eb0a0a098e07a80f9142109062928468846f04e44e042338aea02f2116c4f9138d08ae5848445157908a637682ae844b1814549837515c908065998b2507622a8a0fec3070b5507e62b087f883db159422341e986d208aa042c3130109079e1b185cc83ab06b429d41d3869208fa0e4c36305d506a60ea823e831b006c53e418b82ba0102076c0ed05a104e60ae8138825b00e4096414f8c7a27c2044c3530111048e42d8006823f12347e9410d837a08da044c36f21f902161c58699219901262468048803f13140974015801e007c406811f140e006c7f08085002a429488d81090aee127424183270dce21c473c81e3000e422c4cb401f801e0e342ba8015023e1e8c08f800f071a15d4361801502120434406814b029e129c278801f2382019433380c901121832086c48300c204241b58085023e003c1c686c30aee12742c5828b1ca620340b881230daa0434728814909ba346a091c4332029047e08f80c7002a03140e4800f064600f4268811b82360ab486b411f901a003a042c00f010a00542bb86c30aea0e348af8fe10282019c2548539064e1b9c131887103da447405d4085802a003c2ba838d023e0eb4042411f9eee03bc88e411b855a315a042c4830109044689b8f48810b0444007808502120dac7f0838d0d860b9470941118222021208bc555099e134425583d10ad90446084836b001e0e342ba86c3002a15dc7f0814702820b94033868d069e14e411281c9027e0f442689195006e02ea042c00f00c2005408485770222435c1b5838d0d8618dc1458c5f022e046454a808502e2281c14e8ee7062a0bbc05d81f9084a186a08cc1492369045e1a782290fc602ea088c00f21ae00541568107832a0c8a042c849093e38ec72884df1a35019e2aa853f084e19f2007c00f0126005400780610ae6052c67883e5010a019c0838117090a24c433f869f0221045e0838015001e01841f281b3037a305c08f4111915642ec1bb82011499041e042818d010a005400780610ae6052c678867f094e13c41ed80670ac6401c05c9001182e0db436788070dfe11c431f83e9121d024e852806080cf02140078061002a167c1f280930ac2019c4f24093801e018400a83e512ba3fac51a4085802a003c03085550ae6052c25384f119e222bc363842509c5019e2a38109121229a452581b3009311f42bd400f802a15dc00780491bd6162c3768067093a12546cd81bd14ba1254759861f092a366c0de8b0080cf012400a8deb0aee1bb40078067002a16342c58deb0aee0214245832e810b1d444994067802a16346f585770dda162c43b832e8093003c2418577093a02d42af804900ce06cc7ee8c39012e299a033c00f090615dc24e858b016a16346368d9300920b3404d894c8093003c49884830abe23dc024857b0f7e019c4f14049801e012400a893111ee28d419380851412052477885330a56048c20482cc810b28d46688803059a019e3c283c71449012600784830aee127405a855f020e01240d98fdd1872025c2f9808514b101260838547002a003c2418577093a02d42af8111009230e4049857b09fe23fc0a483150f7e01d467f87250216137408b88ab00cd04462418577093a02d40da8355126623f404d861f0231041e00784830aee127405a81070222046c0de88a882470b6c085411b941e276430f8099023318e4636822d18dd044605a835513ca11dc513410791f2239c4768f7311e1003e00a87a5001d021624a878680cf24ec1de8916801f0214033855f020e003c18681490a8e00542bb811b02f6042c078801b095e439a083c00f202202147788535061a052403381b3002a15dc08d810b1dce02ec30c848312ba157c6ee8914801f019c0078110810b019c007855f010a0464049c5470126041c2a3869106662932083c3331249024e1648a56810b003c03381b5036624940a48355002a15dc18a811b0216041a033c08500ce003c0498119829200542bb83150236042c8c640939416275c7c58a0080cf019c042c327002a003c2bb811b141205240858a3500f210240494067801e00541aa857700ce06f4500841b02920c5408d810a80cf15dc47688eb09063bc48088eb90a6a046c30c83d68093157c0248067090a151c1678fdd0af61ef43e38ee10e0604640f440678092151c2af8d2d0f7a1f1c770870319a2046449d40498a8e019c269400f80f201240e9837f0352176400d8577002a0c9c08d800f0a8e0b3c2aa8109093e120c1198085207e05ec77388da810b0c9c08d8f81093e001c002867706b60dfc26b8141027e10043318123011e02140c58dd705421a9473b84d91cd5048e2aa812308ae067c261408586b6023c042818b069e0a841ce8e78809306a400d81d306fe17642bb8015064e046c1678109009240fc0d281711dce14cc29b80590cfa02ec49e80890ede0b74837829d09060d3c88c839d058d01260d4801b03a60dfc2ec8577002a0c9c08d800f027e079c78d83410092)) (q (ReplayFast.packedGroup 6 0x36a0ddc00f050a18aa087c0010036274a023c7ed0029009e471801b801e0d3400a400f821e158c007801b004e151c25784b0804f072c013815700c2140400740278002192c2bb8027021d003e0078047022e261c0dd815712c2151c000898d0c72120c78b880e8377006c0078047022e260c1a980010f29045e3128014808f003c4c58117008e157c007801b021e06ec24283270396151c2bd87bd0f7e3b843928cd121ce03c40bd81491511072e00789ee8377003c48a4117801e00042bb864b022e18e42418d95093a3b4c16e4117808e003c000898d1bd6045a023c1bb001e0004023877b13dd06ee007801b000206ec0fb81e7131906ee007801b0376072c18881e7a38a260a0e5c1bb090615dc24e8001040506ee0078001022f13e4552410f801e043a023c00f1521010e2b183730085003e00784b9008e045c0078379003618fc30788030e4a12c447b4047808e045c09c81c90c5d045e00784b9001e045c83383d8836705246764117801e12e408b4157a14a079a08bc1170622238a08bc0010c96003c2bb849d09061a4a051c62502ad003e0078117032a000400d80a31469065609c81c90729055e7f58a7a822f00042bb81170c4a0a2c11441178a02003a086c0011469011e000826e801f003c000804713a6006c00080150c4a157c0ab837106a6043468487730e4a13fc51a8b230a8e1a3c337818908ea1bc2086c3710c4a157c0868043022d055e00a88450277000458b41178002012627c8954808f006c007813b022e0004023896f1386239416480488277045c000801b002a18942af859f0af61efc3928125146a0d6c26441258002257208bc0010a8e1514513400f8002003c0fb89d2801f045c0008ed3001e274a08bc00110fa011c030855f0b3e10d42bd410f80022ab2086c0010a8e150c51740ed86a63422021c3530479000600086c3008603b40848575071a006c7f0880d0f5a449477d824f0042056c1908257224503b6000822301da043c00a869b0002088c076810f002a24640dc899081db06ec0da81b31231010e076804302120104190825705ad041e19e82d0808700040218107051a2482083c6250a02000402186250abe03b4083899b124227f4206836f10562ad2021c10701da00040878015021a15d4172811700c2248409d80ed08ce1a5c0838001024a010a09dc4670c821b0c7c184270c85049617982f9079a2ad208bc001021e005428082e4821f03b40008ed3069a1e2a086c139002a25c446a810d1329041e0008223157903b6000801a81471adc25840018002088c051815d101a3f841c680ed1bce04e414f86c3020e018431280132062054c1b5826502760d3c331810f0aaa19c2087c2fb1e4a0b62083c501014503b60008223014605746f388b301da00041118a1681db12c439287bf0b3a24e2051c0a30446000409281b5015306cc49c40a3814603b41a980a90002203424181cb12da238c2b0859d1f461efc3e3836f0e4a1c0c4d391b921ce0e6411989c7054a0ab41388d648147041c2a38223015203b4471898b05de12540518834820f03b40548001119e1e7c4b040ed8152088c4d940a98152043c083882b0a8e0054312855f0aea0004241857b0f7e1f1c39287032372439c0a680f1125a2bbc0768220821f041c2a3801506a618942af848307022454206836f22362a22083c0150c4a0d4c2af800111ee1e7c4f7882b14120dbc11e8f251262046c08340a98002088c14f8015116618942ba8a171272167411587bd0f7e1f043cd87250e1e1f8487385d501e22c040548a9101db046c08b8195028e0504127888881531554242857504461b0c060863d03f207b41e28afa8147157c3124001821e0c5c3d38575021e1b0c0ab800102720bec16380438a02018434b80130c66010c09c8559071a12541cc85070a161dc43bb8b1b0f361c3c3f0856105b2028c32c85190c3211bc23480b907b62a548d0902507920742021c5070f3e2a8a000c15701da0c5c2ba810f0d8625f408689c1008600040ab831701da043c021897d021a27042ac8495071a15d436184d705d2262c08d80a909fe26ec1e282ae8153046c2bb869904661c7c31982bf079e02a430c85c90cb21f9c38190bd0d710ba60ab879f021d010e18b810f00860ba4030869700261e7c4c582d905e60bd41e689a685d30c5c1164157862e15d436188e30272055c163c5010003018434b8f8300260a9c2128427204a17c40004157821e055c076c6250a020b1c17486250abe0c5c087829f060e1e7c4c5811b01d90c1e24a835303520e0411e898b06de101c4d342e980420c5c7f642c7862e0c1c47141f79e9e00520abc01511c6173c174410f8d8615d40fb86970026011c0878f8301c2109c812879302ad043e18b82231612141c4d940a982360b1c054831b021e0d2a18dce8f216214e424f845483ef088c03083170a0226ca076c5750d862de40fb8a2b021e093c3a380ed0b2a110449e4317871a15d414f86c3002a0d341b343119da60052183ced30271028e04780a90146114c06b4047808e008400a42ef9366238c4be87b513150bae00a82e58212266a146c10913fa3fac524422384461b9c5a78325075109f600a8feb12f907e631e862703f21964047841d0c3244dc29f4223844609fc1ca4223851a006c14f8222844328242ea8aea8233) (ReplayFast.packedGroup 6 0x21540304015808e00541a68c491e3e0e2415b4047802a03bc02387fb008e005403a80a38ade11ca023c045008e00541b18f2a8123000404840478002011c36480498c8e2562023c001002a00844ac8b39069a03bc4158323101a29dc2c581d91656127457a800d0132123c17a8c6d1c9639c46238d7a804300045894015808e3d6c00a8a7f0092011c3228f5b002a008456e8def149101260238f5b002a2482023c0011552011c3fe9139000231244ac8b2b14ee145c59c4047802a01160008ada8083334c0d28027867640aa011c5530ade1fdc41e81968037086c1284015802a006c6e083350c8a2a2454880231559006e0008aa9002b005400d8dc1066a191458a8475004e0d4c1b880210516192c02080231bde2952020ca7b15ee18f41478bc90525008658a81c51ea60284010801900dd009e1128b1715c6334440387550dfe090c5808ed3053a2972010ced30935006e000801500362ce40108a770436009c2ac80c1107619fc3418af5070a052418a81b305da050c7f88106804f000400a801b1672008453b85171655008600085670d7e3b4c7a78b2b166212942a482432296107c3ce83370ddd006e00080150036044c595800122362bd417a8fe102660e341b88353053e123c1c987710eee1d7c3f087af0cfe435c319875714ee0da408c401b8002006c5898b390ace1d0431d88070dfe08d40008ed302020e44595401b80023ab45894015802a003c6e08645125a008c4ae4015801e0cd449c400f92b20006000800f0f4e006a000c00f003606f40da88f7002a0d34007801b037a00540108957071e010400084ff00f223ba000c01b00020e3c2bb86ed004d0106007801b037a00540108957036a000447c8f4f0091009e00a80010aee3b4c241864b093a04c200dc01b004e003c0d78716804f011400780a90037009c00d8041142e003c0dc876d008b211400a4041801e0104266800f037201141dc898a808b003c0dc80451da637bc4be4045801e06e44354041802a3d3c769802100c201040238101017213e40008200808300540108f4f1609009e47b893906c6009c47187ff0271009e00a8deb004207744a9401b801e04940dc80010aee2c5c51a89d3008e12541888deb02ae2ab43258887165a2ccc24e856100c218f422684a51802107c5ff8c7c801f009c05186c1008a04240208021022e003c18c8365003600042bb84f90dda0a5451640a3804e01140848041001e078408b83190146151c085818b15c5042e02281090082003c18c8938814701140848041001e0c6400d8a16804f011402081170abe0004013854701460d5c086836f021504360228109008207840008af6821708f44ae40a3808a0424020800f063204ea022c0450146042c08785631242266c34882ab1491042e086810a821f0114087410b81460114087810b0a8e0114199891882170a6c55e40a3808a006c4fe4045808a028c08581110a8e047c090862504fa20442584121823e14042a38563001e1a4414d849512fa26cc2bd828506c21ef47708cd11b9e269a08fc8e30a02141c28584b100c2254c4a28727094e463c3ae866d004a22e2088c10b0146011400d896d0a02141c285862500c228b450e89e3233a463c078866d06b2129c8348a09051e0bdc3ac8f0482170114051810b027227041fd88e2821704e40a640a3808a009c000895d13a614040514045802a042c0228111002a008408f829b0a8e045c2af800f160a12542bd87bd1dc233440218ae2823f005400787ed0a8e0ccc49c4111823e01142a3811709fe13e42af800f002a00045998b2312ba0f1424a857b0f7e1f1c39287030312439c04780f12162044433b86730c46180c3f680010aee1bb41178120823f01141ad8547022e157c00d8001165a257408f84c8808b009c00a800f0fda006c0228ed7142d010e18a804283170ddc3418890829b006c4b6412180022c5c0a68af6821b0054085c3610ed6003a021c149106e042a013c10d0037003c00d813901b6009c0c580430a02142c0308573158e46741988793024215b2087c00115b9010e013801b0316000402185010a0e189456b8f8b148902c6038807705ce0aa40144043804e006c0c585010a0e01840ab8ab8804f009c00d80b10085036e06291a08087010c087801b004e129c1a982fb07321dcc3ad9069000204e40ae869d15ee0a3c06d404380860182087c01b021e009c058c6f70161043e00d80011f8d009e00d8195004d036e8ce8259231d009e0138563003624e408780db15c6125428082f7051e018425386391e0a3c5c40385730a321bfc093c46907b607c2087c01b0272003c06d804300c21b2c06380c5038e46742858afa81b713cc00d40438a02006a013c13b032a006e00d80db03960bac00d810f0086009c24a8127039626cc4be89a706b20a3c0dd810f0086006c4d383770ac626cc1b1800f06fa1afc020839b0d06334427c84ff0af6200c4e389bb0a3a0ce42e28331019e086429b9018824f06a409341cb8086009c312810f0036125476981a98ac606a41cd857a8087006c02180db81b6471408740db8082266a021c01b1366010c00780db06c61a5206dc01b1366036c0ddc15700c1036e00d822c8087006c0d4810f004e010406d89b300861e2a06dc01b021e158c013830f037606a40e9857b0f821c3c11b897d0132)))) (q (q (q (ReplayFast.packedGroup 6 0x113c2288ac706d202e417d8a6101321c4212bc373045e3a44760425186e625142fc8b18849f3c1c76b822f822e093c12884210226126c077822e849f093c128c945036e26ea127c061002a08be50e81b1128906ee43181168223024408841958c3e123c32c41578a5a448207ec19502ae067407e81ba832b08bc0ca812084870f542c983d2838732942e981c3098610941ea419781a6003a09cc5530fee065c8ad80591959047e0c9811f027108fe0008120847b05740c080f50b31038625385710d2e038435c84ef0bfa1342113c0f5012a32e41ef8c328443388426d8d16843f38d437a42038d6a4112100c61f144907ee4d18dc283f309dc113827a83b7024c0fc81db008907e604981f9105605320fcc4870042024c17d81b710e502260be836f01120bd4147904f0ee2146c3b441e7802a1f9403041258b160764738411f824a079c04d811e824b026404a812483a7178c82b41cb83260b3404a8a0e839309cc13189f2837b456c1d541b9836e1cca0d4c88303260b120ccc2f905f6072a0cac0f70329064e04b809913c50636627818319bd061631e8aac82cf34040b38d7482d305bc0b28d2282a3136426d8d3082870cec8a0413d8c7218f454e413b8c7218f454941378a5e342a09ac45f184904c603980a2823319ec85641138a5a3f92080c3730f9103a63758136818f0244007401d850e07dc1438289018e20c400089ef122a00740d5898b214a01844278aa309f601e454b401d803a05a454d40c785120a1c51e40ad984e05b462e40a18aa2428201fc5972305007648a89ef012a28f200dca7b0c3e2cb2004c32b0db900060048335000207245f981e72062080c05c88250596044a004c00104fe0cd4023800117e60cd4004801b060203140fb401b807200dc811400984aa00045f980b906fe15cc0d285c50392429419a83630ad218fc503911d03262a3c41c86d91bb204e2000c37f066a018400a800907720074056865321d615d401f81f902320614000801b044100fe1dc800900c20cd4063803f04060804341863f0fe213f440281bd0ec242e409a81a8807f031c1dc806100120cd4050803f03a50286063801d0012018419a8def02761a8427e81af21720282063c33506fe0ee40308015001202b432990eb0aea011a056c3b906fe0694295853d1e6d02866f78130807f1a840c690b909fa06e200ec37f06c6007414483a0803b0ee4004837f06c6028429e836306fe002405083b9007e0ed400e403f86c60dfc00480a100c20054769822b066a462c406852b1ba6038c056800900c2005419a803f2172031a050c199014214ac8af40c789fa06f201fc119040606a4350811280130dfc06381a51fc20cd4004822d01d23b4c2ae903f017200fc08981431072080201fc335018e3f8481f80b906fe06940748ed3001214ac79b808f007e040406ac487100e1c3c06a403f866a031c7f08047018e40fc1bf81a500123f8419a822d0aba02e441c81f68013031c81f837f034a14ac79b80830b6200fc1b1824f0012099c6e740e9818e40fc1bf81a50a560d8c1d7902a818f0c3c1d7833500c205440aa8829018e03a42c581d9002a08ac09e848708f2079a09ec16f1ce103a62c581d91b26121c00740c782aa05444148335093902860c981991f1a04f200ec0a106fe00746e9400986fe0d8c063918b034a03a4004834f0a62374a063c37f06c614ac29b8f6b1ba502b6056809101420dfc05384f700c200541b1874d22be14ac29b85751ba61274243823d047e0e7c121821f018e07ec13a87148487192c1168e4c847f1b84325822d1ce508f61bf84f705e61b842d94237882e00f4819405380a6084c6ce4053842235d402c8039046e36341028d53047a0fc4201807b0ba2360c105815d1a02304c3a18d4300a6369c2fa82a32086033a11ec2111aea08dc6c682051aa6178411e840f081636546c185bb1f663b643e88d011e760ed43ee8c3e847b08146a982111aea17441058d011e02350a11bc5df0416350c2de83fd0c0216f402c85df0f9e3efc4008d0102e6038c10287891aa5057e0b6815e846b12ec2f2400180021a1a117c0010fb508b60008aaa8457000411f41d980020762069c00101a508a600090f082bf00040af422380023eda110c00112f5086600088c08407000449542018002244a0fcc001131107de0008aa883e3000459541ed800228ca0f3c00112950786000850c83bb000428841d380022a1a0e5c0011565071e0008ae0838b000457a41bd800225420ddc001138906e60008aa0836b000459841af8002291a0d4c001123d06760008998832b0004569418b80022aea0c4c0011349061600089d082af00044b5414d8002273a0a1c001120904ee0008a52827300045324131800229b2092c0011445048600089fa823f000447a41198002238208bc0011641044e000895a822300044a1410f86ba0612086c19d077d042e0419142821315ac2d64107867609b2080c00114e628ec3a08a78819b019406640ef802a01848039001182e05c419d82b51925009e00a8061200e009c80040a9802a01840548553002e401c8008c1702e20cec64982b5205502a600a80611c6a024e000864680df000453b404780022ce200bc017002a024a00bc01500c2011c34b8ed30092154c61281c5002e0064037849a809300040244047802a) (ReplayFast.packedGroup 6 0x7140f6835b09fa45bc1f9872300263b84782804682d705340b5824c83171e64699416b80c205ac375814c82d705ac11581bf018d05ae115823d02d6028605080c682d71bac2008287093e059437386391d32192c12a801d1c7505964e98159829a44f411541178536044414c4109847a356a068c117038e0bdc0c540cd819a329c0888caa819b08bc1398ca8818702dc633822f18c502de139811118c1005600a806080af08f40a94055807a0aaa003c10900aa0b3c05b81e1019a102c6df84171b86177c061816b000e081c1718db11b96015c14682b70f1a1e443c08d3f0d1231ac0f9405580aa0b3402a815d019a00f40f0840b04b60344084908b0e922a3c2b981d10aae0f2c25f888f04c504260b2805481a302dc15d8dc903c203342058dbf082e370c2ef80c3040e36c402b84e9051902de02a82c71b7501560f080cd081636fc20b8dc30bbe030c0b5800700aa341c0ee87ab1f7e118c1468c8508c2015c69b8dc71b62307405b815912ad01560f080cd081636fc20b80c300aa0afa066c0cd188a34dc061816b000e03443e6803700b20184075c08310fe0322068c0371a6e030c0b581e1001e255c0848c251852154c0858cd3200e08ac7d782bc819b34dc6de80c302d6001c0f080d10862003c4ab8589022604246128c290aa625247ff88f1096e24cc6e481ad0d4a307c11540c382d607840758dbb0186102c6df84d91b961aac69b8589016e003a061c16b09ae030c00381e1019a03ac6dd816b03c20f6c10a40eb82d6135c061800703c203ac066cdbf08220332075c1e109b2136c6e58d0701d618244df40eb83c201e426d8d0702d6135c061805903a6056c66580eb033e05b469b822b0b5a466c0078223016e36f20b5c1e10832103c20a8dc31b7e36f40b58dbb02be332c0fd84d909b6074c6e589bf1a0d07ee0f084191b8610546de840f1b7e177c7d981e102d636ec3e98f63058e07720b5c16b199607842078dbf03f6074c0f0840f1b7e081c6d880570832370c2ef828d0f1e1f5420a8fb31b79074e26b84db059105ae0f0807903a6125c0b5822a859b332c0b5c16b1a6d07ee0f0840f1b7e07ec16784191b86177c1038db100ae0a343c88d3f0ecd0b268458d0682cb341c0b28d36857b05ac66541d3801e078404884191b8610546de85bb081e36fc1038db103a61aac6e541fb89b2136c15e8dca83c307ec6df82731b8637340f086b31b7507860fd8dbf04e6370c6e686a91b9608246d882d50ece07ec6df82731b8608bc6de8dcd0d52372c26c8115096a1cfc7b181e1058f05bc69b42c58ad63e0a0fdd04503f6001c4258dc70bda370c0888dbd20de19446e241fb819e08946de90471b85033606681fa82af055c62642bf9b86177c0ee83eb05190af61718d06856f11846e342b5874a054a157c3570de508fe0e4823e855b2d7403042ab8556362c1178d80848700f412142ab84e604446be42a98a5a117c64c8c4c853b15ac2788ebd0a5a161209acded045e377a026c56b0226013409a429b9c6608bc71e429984e638ba14ac1db03ed0a4e706822f1c1507761f881dc851b0fc41f0411188060442143c47f02210a16281811084ff13ec088427387fa0442135c3f9022108de1fb8110845f0fd40884225880a044210fc5ff022105460a8827283a70ff4117419d833a1faa027c04f03a5070654582248333139c33241158b9608da07ec567070d03862a987f700723bd2009c6550025033e1ff8110812f072415e809703e1004e0cc800f01fa15c434b84a709de0244153811509ae1b241d68013105e18cc6fd811707e20384358918f0456121c24e81b707321ddc3f0865b1b2e14a406740e1822a03f41d68199105e045c2b88697094e13bc15380131bf617c400780910d860704070919b05fe1abc243849d0c2639bc6738e77098617742878e628383129c27785f1054e070417f84c720c907066fd84110d71054e238851f08d903f60cc800f071a0454800880d20623f8487180b9022e03f40a9822b090e06e207ec115071a40040cc9031022e3f84009880d211a02e40078e9d04fe1a5c26b86c9043e04ac07e80cf073232dc65d8cb90ee207042f386b30d6209c43a78cc1198608a40fb85b90cba45143e5415382a618b421b81d10072344a0f3c1db022d066613f8020822f066408b41158caa09fc08a800f050a034c8548559004206dc0f3822a824b044423f84990249045632a827f022a15c4142838d22be09aa08ac1150caa09fc115800f1fde034a08ac27f0caa0454142c00f043e065a13ec509022109ee26d84d91a3909d668c84dd1c8909ce69584dd1d4509be09d81b704b109b607186eb0c1205cc1928001236e0a643a2409b8136241a0a7c639029d099e31c895484cb1204088411f8efa044205ac111023e02d42c581d90942124c6364263894e409429f42598c7218f448b425789120442128cd611abe195c6ae41ef83de13ac611843b1f05093e40d8110847b0f74088422fa0e639d43dc41c9835606ee0698044833b05740e4418990de3eea08bc18905ea0672057c1ad0479018e03180ae822306ec0888fff022e3d0485041118222045e375811683772bec11781bb164508be1b9824f143a3a441ab8373045e0e5a127c2511da6093a128c251143a251458c838f022e02a4115822f091e095c5738385060a)) (q (ReplayFast.packedGroup 6 0x20f9c29d0001055e0ab800083e3313400041ed858a00020f4c5870001079e136800081c30384000411982320002026c04d0001079679e800083c313b40004139827200020ecc3ef0001074e39c800081d303a400041cd8d8a0002089c113000104de09b8000826304c400040ef81de0002011c0230001028e0518000838b185c00041bf8c8a00020ddc591000106d64238000835f33f400041a1876600020cfc44f0001066e2d68000832f17a4000418b84a600020bfc621000105a6411800082b318d400041559a3e00020a6c24d0001052682e8000828f3094000412999260002093ccc900010496657800082433afc000411b9baa0002087cdc1000104366698000820b1fdc00040fb962a000207bc7ef000103ce804800081cb3f9400040db8c62000206bcfff000103562b5800081a7153c00040d18ade0002063c6e5000102fe2c48000817b161400040bb8b06000205ac57f000102c62be8000815f154c00040978aa20002049c0cf1cc102460488d89045e35fa048c26b019e35f2044c3570209020631c816480df1bac000406781ee06ac2c6404989b20182023cce509b2337a022c00106d237e2021c26504ae2532017cf53000100961c180008043017c02d8ebc801f08f471e40018002003a00ec14b1bc90006012814d009200844228045012200040f6817d005e007437390a500860182017c02101221b9c00081ed00ce008442290a500c200bc023806f004202bc0e280d519a100be01090a500c20c9c04083a1067e00040f680450172069c0d0855d0266011c06d80b906b605f41478fa70d060b7c0f2802f04ee07da040c37f00410006000802080cf0084422818100f202d2021c0db008e097c037402180860082022c0430122011401080670dce011a033c043004200940a6884522fe00746f7806e80870094048838f0dda05a43648165002a07b40d880d3008a010c0e28091071e05a401286ed0d92059400a81ed03620d5c1c6857500c21b0c17a836f233e17e43b887730eee1d7c392870f0fc246e410c81f1036a121c0498133028e05043d780670cfe1a0434285390dc618cc32c865b0c3216dc05d808f055e022406b80fb01e6020430580bf048d024e048838f025100960868021021e043405e80d3018e02c403080d1024a009437684fd036a046c14290b101b6024c04b81ec8127031c08686ed023602f41cc87770fc2043c058806101ca0a14090867f2162076486540258162018405e80d3021a03441cc8285012604943b9875b021e010c06d8025024e07da012c15d03da067c8678024824f0a3c06386ed008608a43db835316f20a2c304842b216201bc10d871b0369024e0f88043021a024c05e80d3021a034409281f7017a0e6424780b100c20a143bb87e10ee208740e2821901ca19fc340868521ae18cc32c865b0c3a062a092c0bd0375048608780bd16f20a0c0bf40d182ba010c068410f82423f840874121808602c4845410f8126043606386e7017a034c00081210162018402386a101b7010c0e240b1816202f60db81ab03e607b2058c1690086004c05880471e0a0712058c04302ba034c000819f094e08fc0f6835b03a615cc0098803100e1c9437f8187008e071428c8515090e18e417b828f024d026e4a6809b11ed02be007808f012a3ce40f6408580b60782031ccdf045e3372021c0430aea18540318043015e02f4010808503d2003c85c804902361a6418985c103ce0492042c0bd008602bc02480c704661b54042833d052e02c205ec043101a010c03180af0aea0e141a18063008602bc503800f217201242ba86c9070a008414580bd02ca0c4c8138637036e078c88e872f1ab20bec0d74049a236010e02480db021a010c0008063061e20bc0b581ed070a065c022800f07420d84113806e821b018c02480db001e20bc1f98047000207b400e804302d61d040e988030e4a043c144806e8087031c06d806302920c5402190111de205ec36b822d00a6358a06dc06301b6010c0248845001e011c0378def03ed036e031882f01b607b408681bf02d5043635680db80020122058c3131eea05542ac80db086e066c058903c80c70434031815900260802031c0630091043603180c722361bb2031c00f070a00040f68207035640c40b58ef1061a404429b810d05220c0c1af85a103fa0734031410d840e003c00081ed035640c40b59011061a052488d80c704f2095400e810c840f00040f6800f070a081c0a48845034202e40da854b229a01ba103c14d000207b410381b50d9602e40cb800f047e0d6c8b78729090e44b2103c16b0403018427e81b482d3004c049416782d2059a073c4c101cd07ee11081f98d5607d613d82748083154c2b7804083e7000401041d383a607b20f0c54f00f609a443741dd9c7208bc723408b8116020c22e41db806a0f0a0e4ce1f045e38820e3c57f102906ce35484ee81ef08044f140f5945a03d4076cad501ee27f2057c02103da1a64057800f038e06c414a804501da1dc43a7880d21ae06cc05c8260815f02bc0ed800e815f02bc364816503da003c0e482fb004102be0e381ed101a00847f0814d008a0c4c50380ae83a703d40e441c7832e446c356410d86160dec0fa8edf03f21aa40864121839204820cfc19f029a07b40dfc1ab001d067e0a6819f02420724007419f836a) (ReplayFast.packedGroup 6 0x385437d82d30e7a1cfc3828f8705fa0a7c15191b70fea3a0c0c084c10056030c03f802d023a0272015c43f036a05d2001c0cf022e000c10e806104fe08f4740820b026a171c01987371ee21fcc0ed40038056045c10e811104e6000c1058dda800709cc067804700c209fc08b8c79054200c42178735059e1c6408180dd01be051c02d81890556000c05b8037026200a4145804d814a126a015c02b022d011e08b811902d600ae108806d02de0aaa00ac3571411003e888903c800f028403c800680170ca400f90c6800f001c005804d00c200ac632800f000e013463281170876112c837803d002a025c194801f04e62f047108cdf1c7e00740c1818d1c8e02c40da804700a612f43e140538652001c35c40478332027c02385ef1c81011e5e081c31c860a944fe402b8652001c00f810500d5002e1948007003e002c24d8e4900d609cc01e83d51c76165c1f3400b800e007c02981fd07b6045a003c01f0652001c8638060800f03e426b87c5003e002c38481f50d4e083c0038161049d002e07c84d70f8a042400f832900c6083c003873b085a045425a85cb007a03cc26b87c501ca052409f906f08961aa403e8047001638846278be50055002e25a84d9001638ac62a823100570a84015406381f2135c3e280631c5e136471b86a903b9018e07c822f09ae1f1400f8063065207240ae82090526083c00382a100661cd47c382fd05aa391c3548e4481f3135c3e28419014238ec26c80bf0d523942050c17908ea03e2035ce311c92388c0af8ce0803f05cc00ec0d11706046400f828b003a0134030819b021a01640d283471fc2043c0508c65140e05c406481f5040e1aa4355870706123c7404f81e2803f007402680d10336025c0868059034a0d1419d8b8318ca0324052801f020e092410780bb20de045a00fc0d1170608441028213003a013400a80610336025c08680b9034a3f84050801f0c3202ec7d68c6508ea3dec21e812700d61ae42fd866102c501ae08c810f038219fc0358119021606c40c28b168217053c32c87df0f36047a035c2590cb21f7c77086cd12b9007608680d1034a0cec00e80af002e40aa00fc11900d50076086810b00f2028408c80d117060694049801d00c2007c035c28b0416050a00fc0a101260ca40bd810d00b203445c181a5021e041c097806b03fe07d200ec01d003d04be26b812f0d521f140fa412f8652046410b84eb207204bc17886b882372a4458b8b010db224e2050c0a100f2046a08cc0d700f2046424d411d819a0aac06580c2823301bc050401d80a60f6c06a801c813f027c0698dff1d1a105405d409f823a034c746809f0272031c1908dff218a04640bd80bb0416420403084010262064a0efc23d0aca1ea40a94193801e192c1398e411c7d060e6ad82731abd04e60698dff0179027e10790c4805700ac0c180030ec6027a056c14d1fc22e0c137409b81a2066a024c58b015a019c0248c20807304e401c85d122c6043204ac09b03be064c04a8a2483bf026c0c98a66839f02bc7b041b3812e02f20c5c54111d9058626d816101be08d4721417584423a120a3cd2b02223492082c0f900a2034c07240f9812e0392059c2b90166041207ac19d036e220a040c26f010103b60d181a50712281a024c0ed053e03e407a400b8016062c0244145887a05d2070ce591caa194472d40118cd6456c00880e0825f0a2c08b406d80da0852093c2ab0d52049c1564093893609148228113114a033c354900501ae018409780150126044c0a24093808608f413f812f019e03447788b090122082470c86b30d52024c74d82d5125206c45024145819e034c1f6412f84560a1403080d5025e06cc06740ff81aa03fa097c0d500a203fe069826881df01bc04580d681d70a14030408b8142126a026c05307b6035404b819b003e129c16d85a703160014045401f8296013424d80ef003d01b6075822f1cc9007e0a5805307b601b475e817b003e13d435486a5025e082c08b40eb87b608dc10d406d844602fa00fc329007a01446118ca5012e051c21d800500da022c0bd809701aa03ac077801e81d703540e7408b81aa0514273820680db00f465281150d71014e036805300f201cc06a814b20021084803804d0676129c07581ef194a04a40978329218d014e03c806d00e6086407f9001200e0cec07581290936014c64c81f1022d014e80380d500e621fc03680c900f2052c0fb82190936022c30c8fad20020cec0758129214a004c05c83470776077c4138329218e03fc23a8225042e014c12c82b50cb1014e05c8053030a089c1ab81b10e021caa113d1a3141106168d18ae280a7014c58b81b11469014e0c28052842b0854736422581aa1ae411c82c1003d07c606a8097017a082c10890c7003a052c09786a509e903fe07f814b024f13d40f886a90a5a049a111c127012e126a10cc079022610820d9c0bf022606ca10ac1111cc1033e06782250429033e10c826b019e3a0210cc2191d0d08860888ea4843b0874117811119dd0876675827319d1086e1398e60843308bc74a421584e6044473f4207812e3c320bcc479090e2532097c17302f2035401c887f0346073c0b8812e8127081c1358092840f398c1178e6a838f32840888c9c8003071c000404180820002100c81f00010216042800083fb090c00041f78552))) (q (q (ReplayFast.packedGroup 6 0xe940ca401b802a005c00d800d0db20dcc76b91a70dba0d4440580b9033e1c0c0b48ec11511006e76b91a706a2202c0cf845915d5005e00680af024200c4050801f02ca005458b8b2d001a005c01781e9004a023c57b8aad05f20c7200bc00d0036162c53d8d6101320a2c61e8c9b02d100560068031001f056401c40098012003c00f8015162d003e004800f146a005609081d9018e004c0cb81cd1fc2438c40680971ad231d424d80790ca5003e004803301a20574007819b014200a400a81bb002e2cb200ac015001900a6068800d001e066c050802880670024007807902c900a66b480c7005205a405c8033165900a63258017027a358a00ac169017209c401981c51659003e1ab800f02ca002c6328015012e034c24d805101210056068800d000e002c632801d021e028400f81210176126c10982ab00aa112c21d80a3027e0a2c545808d072e02e4380400f81420574007849b012e0484068800d02ba00545c18169017206e406c82f90e1a1c944288029206203aa014c0d1010a2bc200ac0d1001a05741ab87b1034e068c1b68385010a0e5c3b987770e4a1c3c42880d901822a92007c0d10002036c00780288013005415880d10142007c004819b001a00f405c80c102d22a4201ec00d0c7203643858ee10f363c1408f82e115c5002600686390ad21b2408d8b0102d202e40044015804e005400691a71dae201c1968755050204c44f74015801a009c4b68f8b234e3b5c4f1880710160cb41a987550e060a044fe8ec113de092c00a4027803e285a00bc4cb001a17e451a400d803e24e400680171229003601e800d0456009c005895712a6028c03a827e802f00f44a6841f001a08ac013800b12ae254c00b88f70a9a05f4020863d01fa25740ec80790935009e01e800d0456074c4ae8041013e248417a8017114225348d382cb09aa02e40b48914802f02bc00b8026801b00f44a68043125a065c4ae800d11ee07a47b38906801b010c496819712ba0dcc0068953007a2534161825d12420acc4834043801a254c01e894d06de0be402188a111ee06b42a688190586075404a89210ee619ec392818701e237a2021c00d12a606fc4ae815d217224843508061010e03fa006c00d10a21c943b981ad06ae075449681970e562572006c8f7037e25740ae80af01ca11d401e894d0936107c7b38101120e02e401781e90156029c248800c8083043c496403f81a2025c29f843b017500f6023895d0092012c027805300ae03440218005008202e40b4803d034624b48d388070dfe201437e803f11c5015e02c8042809f012c024804f00a71e9401c404f80860ac447b404b81a203dc0244041850e0dcc027804100c210740f6404980a6010c025903100ae014c025903100923b4c021895d0826241a024c043009201660d688f68093010c024805785f224b2024c0d10336010c4ae827d0091014e025800b11c5012e4ab80430136014c2df82590096159c3688805100e1bf437f80d112ae010c143804f01720a1413f88df034600f401f892880a7026c029804b8096255a029c0d112ae010c04b80bb02d211d405c804f847a469c31c88070dfe054a025c27f12a9012647982670111011e04b81208087007c49c4041850e1f2201fc6390ad204cc0a589570d060a1c11e824109c100f608781970b7e234c4e9863b01a237c4403819b070a40c437f8287034e018405c8056806b02bc0c7403383621602018c119015100b60e5818b1299007e19280d100de049403786d301a200b4018806f0d7a03bc0f0801f035e04641bf80e9075244742328289009206a4663806719f100c607781e7029900b6077841901ad007e068806f0232007a015cc2d09b631a2014ccbf02da35ba010c10500050036068800d1706068c0208171005e01c43a6400d815e21bc329908b0165000600680bf00520004006832900420184067803d00f6016c10881f8804300a4000800d0652033c01e807b00b600840ab400d805200041948211001a0bcc08b803d20de01ec070805b004207ec030400d80560034325402b8d92004c0758164801b05a48b1803d022d0006632802901aa0ca4000800d0422181c106805f0226456c0f2903d039e02fc115915b00f6024c02181bd04a2048c48381ab13c5003609b80018652126c11186ab001a000421e823900d208440de866a80030ca411180d50cd6000427280ec801b00c40348dfb00520c941948223063e126c35586b1000a00b400680330256025c23a80130422181c10685af08ba107401a80b900561cbc5a38a710202296a015c12b0056067407a810102c900d6303812b040600ac441823b038e02040658c528063088c01980d500620f8a019c03f208900c624d83290c0e16bc89b400d86520c7c24d82230d561ac4002802d0c5a00c40068065092100c6111800509360ca418f86ab0d620044016c09701aa129c8e082a7040e0f04338402b99ba044467140298d66022c05f401f836608aa00cc07700e200a2001c0cf022e0184108806d0006007c81e85d10096017402c820b019a0a1413f822b085a025c00c8151026a00ac11785c7006a051c70d81db05a61dfc647864d1d421bec02781eb0cbe176c74f825501ce19240bf906480573a0426d8d268033007c115842d207a0164066805d00321744108806d022209cc10f8d251bb6) (ReplayFast.packedGroup 4 0x1ae424d80b50876130c3e14015801a034433f801f00f20014003800b00c200740a0813300620044050813100e6084c145813f0042000c440849b007e1f6404b84a30172048400a813b03bd005600681b1029e077a000c00906520004008801500360554189831f0d56006401180e3025a021c0bb401981a2066c01281690f5a080406286db0031006e06880010336006c1154015801a0344000819b045606dc00f81a31f5a06945c181f3015a05c419d834500c2084400c820d01060924015812900590046068800d003e0054000819b0022068c0d28b8300ca032419d8083025200741158017836e06ac50b401181a20054000819b00220ca41154015802a005c008c011003603ec207849a803700340d581b7004d0046068800d0356007c0db815d012e066c05e80bb080213940da843f142e03440cd8005080213941038069012e02ec3278010802f005400b822b001601e4632401781a201a4050801f012e066c05d80051a4210047b6814b09ca0594103853f03a210740a2843f0076005c1458169017204044d9401781a20a0c0eb814321d50056068801d01da068c007822b0336458a007c0d11f5a02b40b34009801200340188015001e08aa00ac017015e0484050801f002a006c00685690c72046c580802502d2107c52e80b908de)) (q (ReplayFast.packedGroup 2 0x14009887f0023192c040816f1c4d002e11580070016001443f83a70515002e06880af006a17ac327802f0321001e00b800c800b0684420815b211601148e6400380020024008801f003a002c0038079000600dc0988213027e0a2c02680208007034403c8005000e002c00e8011002a084c01080030d76) (q (ReplayFast.packedGroup 1 0x6ac07d8a16800f0344006801f033600e47f1400581a2007c24d822b00ee01c4007800b000a001c05781bf006a17ac32780c500210016115800f003e) (ReplayFast.packedGroup 0 0x120004001800d003e001c1158005036e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28625 : (runProg 6 (evenMask 217) (s28625,get4 s28625 0) p28625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h24 h39 h44 h56 h62 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z5127,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1830,Z6615,Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),Z7544,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4462 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1200,Z5521,Z1200,Z1200⟩,⟨(R u39 Z2037 39),(R Z7080 u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3015,Z7735,Z3015,Z3015⟩⟩,⟨⟨Z482,(R Z4804 u72 72),Z482,Z482⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5723 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u44 Z2249 44),(R Z7303 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3337⟩,⟨⟨Z671,Z4967,Z671,Z671⟩,⟨(R u93 Z1583 93),(R Z6312 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),(R Z7447 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4011 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5158,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),(R Z6902 u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2759 u62 62),(R Z7634 u24 24),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z281,Z4556,Z281,Z281⟩,⟨Z1321,Z5567,Z1321,Z1321⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7112 u24 24),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3044,Z7784,Z3044,Z3044⟩⟩,⟨⟨Z503,(R (R (R Z4836 u62 62) u72 72) u126 126),Z503,Z503⟩,⟨(R u124 Z1455 124),(R (R Z5781 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2304 45),Z7345,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3434⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4995,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1653 u80 80),Z6384,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2511 113),(R Z7479 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,Z5432,Z1132,Z1132⟩,⟨Z1956,(R Z6943 u80 80),Z1956,Z1956⟩,⟨Z2828,(R Z7656 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4701 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1353,Z5610,Z1353,Z1353⟩,⟨Z2172,(R Z7196 u80 80),Z2172,Z2172⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u79 Z539 79),(R Z4862 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1488 93),Z6068,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z7405 u80 80),Z2329,Z2329⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5027 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z6460 u24 24),Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R Z7504 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4183 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R (R Z5471 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1983 39),Z6992,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2927 113),Z7688,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z429,(R Z4746 u72 72),Z429,Z429⟩,⟨Z1389,Z5658,Z1389,Z1389⟩,⟨Z2215,(R Z7230 u24 24),Z2215,Z2215⟩,Z3261⟩,⟨⟨(R u44 Z569 44),Z4907,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1528 93),Z6224,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7429 u24 24) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3575⟩,⟨⟨Z927,Z5097,Z927,Z927⟩,⟨Z1789,Z6528,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z7526,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R u68 Z1025 68) 84),(R (R Z5136 u62 62) u126 126),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z1847,Z6660,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7567 u24 24),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4475,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1238 84),(R (R Z5530 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2042 56),Z7085,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3022 u60 60),Z7743,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z488,(R Z4812 u72 72),Z488,Z488⟩,⟨(R u124 Z1443 124),(R (R Z5736 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2257 44),Z7309,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3376⟩,⟨⟨Z695,Z4974,Z695,Z695⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6332 u80 80),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7453 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,Z5172,Z1091,Z1091⟩,⟨(R u109 Z1917 109),(R Z6920 u24 24),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7640 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z291,Z4587,Z291,Z291⟩,⟨Z1328,(R (R Z5579 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u109 Z2115 109),Z7131,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3083 124),(R Z7795 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z507,(R Z4842 u72 72),Z507,Z507⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5805 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2312 45),(R Z7361 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3455⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5002,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1657 u80 80),(R Z6400 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),(R Z7484 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4116 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1142,(R (R Z5441 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1962,Z6950,Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7661 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4730 u62 62) u126 126),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,Z5616,Z1357,Z1357⟩,⟨Z2182,Z7202,Z2182,Z2182⟩,Z3211⟩,⟨⟨(R u79 Z544 79),(R Z4869 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1493 93),Z6180,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R (R Z7410 u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R Z6479 u24 24),Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R Z7509 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,Z5480,Z1180,Z1180⟩,⟨(R u39 Z1998 39),Z7005,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2939 113),(R Z7696 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4755 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5671,Z1407,Z1407⟩,⟨Z2232,Z7248,Z2232,Z2232⟩,Z3300⟩,⟨⟨Z577,Z4912,Z577,Z577⟩,⟨(R u93 Z1534 93),(R Z6248 u24 24),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3589⟩,⟨⟨Z954,Z5104,Z954,Z954⟩,⟨(R Z1813 u103 103),Z6564,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R Z7530 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3975 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z5141,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u68 Z1854 68),Z6680,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2714 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z249,Z4527,Z249,Z249⟩,⟨(R u93 Z1281 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2047 56),Z7090,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3028 124),Z7761,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z495,(R Z4819 u72 72),Z495,Z495⟩,⟨(R u84 Z1447 84),Z5742,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R u44 Z2267 44) u60 60),Z7314,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3397⟩,⟨⟨Z717,Z4980,Z717,Z717⟩,⟨(R Z1627 u24 24),(R (R Z6347 u64 64) u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2494 49),(R (R Z7460 u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z5181 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1937,(R Z6933 u80 80),Z1937,Z1937⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7644 u24 24),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4616 u62 62) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1336,Z5589,Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R Z7169 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3091 124),Z7810,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z511,(R Z4849 u72 72),Z511,Z511⟩,⟨(R u29 Z1475 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z7386,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩,⟨⟨Z791,Z5007,Z791,Z791⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6416,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7489 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4142,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,Z5447,Z1146,Z1146⟩,⟨Z1968,(R Z6974 u24 24),Z1968,Z1968⟩,⟨(R u56 Z2841 56),(R Z7665 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z368,(R Z4736 u72 72),Z368,Z368⟩,⟨Z1362,Z5632,Z1362,Z1362⟩,⟨(R Z2186 u108 108),Z7206,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z550 79),(R Z4884 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z6188 u24 24),Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R Z7415 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3538⟩,⟨⟨(R Z907 u20 20),Z5050,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,(R (R Z6492 u24 24) u64 64),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z7513,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4366,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1184,Z5493,Z1184,Z1184⟩,⟨(R u39 Z2002 39),Z7013,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2970 u60 60),Z7707,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z459,(R Z4759 u72 72),Z459,Z459⟩,⟨Z1411,Z5692,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z7266,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318⟩,⟨⟨(R Z586 u4 4),Z4953,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u29 Z1555 29),Z6284,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z7438 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3614⟩,⟨⟨(R Z960 u20 20),Z5114,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z6584,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z7535,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4002 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5147,Z1042,Z1042⟩,⟨(R u68 Z1863 68),(R Z6700 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2734,Z7597,Z2734,Z2734⟩⟩,⟨⟨Z263,(R (R Z4547 u62 62) u126 126),Z263,Z263⟩,⟨(R u93 Z1293 93),Z5550,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7094 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3032 124),Z7772,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z499,(R Z4827 u72 72),Z499,Z499⟩,⟨Z1451,(R (R Z5759 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2299 45),(R Z7334 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4986,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6364,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7466 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4070,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1121 u24 24),Z5424,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,(R Z6938 u80 80),Z1948,Z1948⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7651 u24 24) u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z300,(R (R Z4668 u62 62) u126 126),Z300,Z300⟩,⟨Z1345,Z5601,Z1345,Z1345⟩,⟨(R u44 Z2151 44),(R (R Z7190 u24 24) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7835,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z533 u15 15),(R (R (R Z4857 u62 62) u72 72) u126 126),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1483 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R Z7400 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨Z795,Z5015,Z795,Z795⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6449 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z7497,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4167,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,Z5455,Z1161,Z1161⟩,⟨Z1973,Z6984,Z1973,Z1973⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7681 u24 24) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4740 u72 72),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1380,(R (R Z5641 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u44 Z2197 44),Z7219,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3246⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1505 29),Z6204,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R (R Z7423 u24 24) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3563⟩,⟨⟨(R u84 Z922 84),Z5091,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1763,Z6512,Z1763,Z1763⟩,⟨Z2574,(R Z7521 u64 64),Z2574,Z2574⟩,Z3801⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4422,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1196,Z5502,Z1196,Z1196⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7045,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2987 124),(R Z7711 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z475,(R Z4767 u72 72),Z475,Z475⟩,⟨Z1419,Z5710,Z1419,Z1419⟩,⟨(R u44 Z2243 44),(R Z7286 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3325⟩,⟨⟨(R u68 Z605 68),Z4959,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1568 29),(R (R Z6303 u24 24) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u44 Z2453 44),(R Z7442 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3618⟩,⟨⟨(R u84 Z971 84),Z5120,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u44 Z1823 44),(R Z6599 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2617 113),Z7540,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1020 84),Z5129,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u44 Z1832 44),Z6624,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2662 124),(R Z7545 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4466,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1228 84),Z5523,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7082,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3018,Z7738,Z3018,Z3018⟩⟩,⟨⟨Z483,(R Z4806 u72 72),Z483,Z483⟩,⟨Z1440,Z5724,Z1440,Z1440⟩,⟨(R u44 Z2251 44),(R Z7305 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3339⟩,⟨⟨Z682,Z4968,Z682,Z682⟩,⟨(R u93 Z1590 93),(R Z6316 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7449 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4012 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),Z5160,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6903,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2770,(R Z7635 u24 24),Z2770,Z2770⟩⟩,⟨⟨Z282,(R (R Z4582 u62 62) u126 126),Z282,Z282⟩,⟨Z1322,(R (R Z5570 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2083,(R Z7114 u24 24),Z2083,Z2083⟩,⟨Z3051,Z7785,Z3051,Z3051⟩⟩,⟨⟨Z504,(R Z4837 u72 72),Z504,Z504⟩,⟨(R u84 Z1456 84),(R (R Z5788 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2305 45),Z7349,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3451⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4996,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1654,Z6388,Z1654,Z1654⟩,⟨(R u113 Z2512 113),(R Z7481 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1135,Z5434,Z1135,Z1135⟩,⟨Z1957,(R (R Z6945 u64 64) u80 80),Z1957,Z1957⟩,⟨Z2831,(R Z7657 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4702 u62 62) u126 126),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1354,Z5611,Z1354,Z1354⟩,⟨Z2179,(R Z7199 u80 80),Z2179,Z2179⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z541,(R Z4863 u72 72),Z541,Z541⟩,⟨(R u93 Z1489 93),Z6080,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z7407 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5028,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R Z6464 u24 24),Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R Z7506 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4184 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),Z5474,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1984 39),Z6995,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2928 113),Z7689,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4749 u62 62) u72 72) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z5661 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2229,(R Z7232 u24 24),Z2229,Z2229⟩,Z3263⟩,⟨⟨Z571,Z4908,Z571,Z571⟩,⟨(R u93 Z1529 93),Z6228,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),(R (R Z7430 u24 24) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3581⟩,⟨⟨Z934,(R (R Z5100 u62 62) u126 126),Z934,Z934⟩,⟨Z1799,(R Z6532 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z7527,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z5137,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u68 Z1848 68),Z6664,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2688 49),(R Z7568 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4494,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5531,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 Z2044 56),Z7086,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3023 u60 60),Z7744,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z489,(R Z4815 u72 72),Z489,Z489⟩,⟨(R u84 Z1444 84),Z5737,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2260 44),Z7310,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3392⟩,⟨⟨Z696,(R (R Z4977 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1594 93),(R Z6336 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7455 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5173,Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z6924,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2783 u120 120),(R Z7641 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z292,Z4595,Z292,Z292⟩,⟨Z1329,Z5580,Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z7139,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3085 124),Z7803,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z508,(R Z4844 u72 72),Z508,Z508⟩,⟨(R u29 Z1468 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z7364,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3456⟩,⟨⟨Z788,Z5003,Z788,Z788⟩,⟨(R Z1658 u80 80),(R Z6404 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3725⟩⟩,⟨⟨⟨Z88,Z4118,Z88,Z88⟩,⟨Z1143,Z5442,Z1143,Z1143⟩,⟨Z1963,Z6951,Z1963,Z1963⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7662 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z355,(R (R Z4731 u62 62) u126 126),Z355,Z355⟩,⟨Z1358,Z5618,Z1358,Z1358⟩,⟨(R Z2183 u108 108),(R Z7203 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z545 79),(R Z4871 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1495 93),Z6184,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),(R (R Z7411 u24 24) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3533⟩,⟨⟨Z883,(R (R Z5045 u62 62) u126 126),Z883,Z883⟩,⟨Z1752,(R Z6480 u24 24),Z1752,Z1752⟩,⟨(R u113 Z2551 113),(R Z7510 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4362 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z5488,Z1181,Z1181⟩,⟨(R u39 Z1999 39),Z7010,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2942,Z7697,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R Z4756 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R (R Z5678 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2233,Z7251,Z2233,Z2233⟩,(R u124 Z3309 124)⟩,⟨⟨(R u44 Z578 44),Z4916,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1552 u126 126),Z6252,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),(R Z7434 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3591⟩,⟨⟨(R Z957 u20 20),Z5106,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1814 u103 103),(R Z6568 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z7531,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3976 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1034 68) 84),Z5142,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1856,Z6684,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7587 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z258,Z4534,Z258,Z258⟩,⟨(R u93 Z1286 93),Z5541,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2049 56),Z7091,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3029 124),(R Z7767 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z496,(R Z4821 u72 72),Z496,Z496⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5745 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R u44 Z2268 44) u60 60),Z7318,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3399⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4981,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6352,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z7463 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R (R Z5185 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,(R (R Z6934 u24 24) u80 80),Z1943,Z1943⟩,⟨Z2787,(R Z7646 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),Z4651,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,Z5593,Z1341,Z1341⟩,⟨Z2133,(R Z7176 u24 24),Z2133,Z2133⟩,⟨(R u124 Z3096 124),(R Z7811 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z512,(R Z4850 u72 72),Z512,Z512⟩,⟨(R u29 Z1476 29),(R (R Z5852 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z7390,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3491⟩,⟨⟨Z792,(R (R Z5010 u62 62) u126 126),Z792,Z792⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6428,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z7490,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,Z5449,Z1147,Z1147⟩,⟨Z1969,(R Z6978 u24 24),Z1969,Z1969⟩,⟨(R u56 Z2843 56),(R (R Z7666 u24 24) u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4737 u72 72),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1368,Z5633,Z1368,Z1368⟩,⟨Z2187,Z7207,Z2187,Z2187⟩,Z3237⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4887 u62 62) u72 72) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1501 29),Z6192,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R Z7419 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3539⟩,⟨⟨Z908,(R (R Z5056 u62 62) u126 126),Z908,Z908⟩,⟨Z1760,Z6496,Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z7514,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4378,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1190,Z5494,Z1190,Z1190⟩,⟨(R u39 Z2003 39),Z7029,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2975 124),Z7708,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z465,(R Z4761 u72 72),Z465,Z465⟩,⟨Z1413,(R (R Z5696 u62 62) u126 126),Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z7269,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3319⟩,⟨⟨(R u68 Z593 68),Z4954,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1557 29),(R Z6292 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7439 u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3615⟩,⟨⟨Z962,Z5116,Z962,Z962⟩,⟨Z1819,Z6588,Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z7536,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4006 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5150,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),Z6704,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2737 56),Z7599,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z267,(R (R Z4548 u62 62) u126 126),Z267,Z267⟩,⟨(R u93 Z1299 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7107 u24 24),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3033 124),Z7774,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z500,(R Z4828 u72 72),Z500,Z500⟩,⟨(R u124 Z1452 124),(R (R Z5772 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2300 45),(R Z7335 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3422⟩,⟨⟨(R Z722 u77 77),(R (R Z4989 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1632 u24 24) u64 64),Z6368,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4074,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1122,Z5426,Z1122,Z1122⟩,⟨Z1951,(R Z6940 u80 80),Z1951,Z1951⟩,⟨(R u56 Z2796 56),(R Z7652 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z303,(R (R Z4686 u62 62) u126 126),Z303,Z303⟩,⟨Z1349,Z5603,Z1349,Z1349⟩,⟨(R u44 Z2152 44),(R Z7191 u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7844,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4858 u72 72),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1484 93),(R Z6044 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z7401 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨Z796,(R (R Z5019 u62 62) u126 126),Z796,Z796⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6451 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7501 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4170,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,Z5457,Z1167,Z1167⟩,⟨Z1974,Z6986,Z1974,Z1974⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7684 u24 24) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4741 u72 72),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1381,(R (R Z5645 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u44 Z2198 44),(R Z7227 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3254⟩,⟨⟨Z562,(R Z4897 u72 72),Z562,Z562⟩,⟨(R u29 Z1506 29),Z6212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2381 u126 126),(R (R Z7425 u24 24) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3564⟩,⟨⟨(R u84 Z923 84),Z5092,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z6516,Z1765,Z1765⟩,⟨Z2575,Z7522,Z2575,Z2575⟩,Z3813⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4426,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1197,(R (R Z5508 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u39 Z2034 39),Z7054,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2988 124),(R Z7722 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z476,(R Z4800 u72 72),Z476,Z476⟩,⟨Z1425,(R (R Z5715 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u44 Z2244 44),(R Z7291 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3328⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4961,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R (R Z6304 u24 24) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2459 u64 64),(R (R Z7443 u64 64) u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3619⟩,⟨⟨Z979,Z5122,Z979,Z979⟩,⟨Z1824,(R Z6600 u64 64),Z1824,Z1824⟩,⟨Z2626,Z7541,Z2626,Z2626⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z5131,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u44 Z1835 44),(R Z6628 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2668 124),Z7553,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4470,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1229,Z5525,Z1229,Z1229⟩,⟨(R u39 Z2039 39),(R Z7083 u24 24),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3019,(R Z7740 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z485,(R Z4808 u72 72),Z485,Z485⟩,⟨(R u84 Z1441 84),Z5732,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 Z2253 44),Z7307,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3373⟩,⟨⟨Z692,Z4972,Z692,Z692⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6320 u80 80),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7450 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4023 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z6909,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z7638 u24 24),Z2779,Z2779⟩⟩,⟨⟨Z283,(R (R Z4583 u62 62) u126 126),Z283,Z283⟩,⟨Z1323,Z5571,Z1323,Z1323⟩,⟨(R u45 Z2084 45),(R Z7115 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3079 124),(R Z7786 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z505,(R Z4838 u72 72),Z505,Z505⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5800 u62 62) u126 126),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2306 45),Z7353,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3452⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4997,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1655 u80 80),Z6392,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4114 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1136,Z5436,Z1136,Z1136⟩,⟨Z1960,(R Z6947 u24 24),Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7658 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4703 u62 62) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,Z5612,Z1355,Z1355⟩,⟨Z2180,(R Z7200 u80 80),Z2180,Z2180⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z542,(R (R (R Z4866 u62 62) u72 72) u126 126),Z542,Z542⟩,⟨(R u93 Z1490 93),Z6116,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z7408 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5037,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R Z6472 u24 24),Z1749,Z1749⟩,⟨(R u49 Z2531 49),(R Z7507 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4314,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),Z5476,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1987 39),Z7001,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2933 113),Z7691,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4750 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,Z5662,Z1402,Z1402⟩,⟨Z2230,(R Z7236 u24 24),Z2230,Z2230⟩,(R u124 Z3296 124)⟩,⟨⟨(R u44 Z572 44),Z4910,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u93 Z1531 93),(R Z6232 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7431 u24 24) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3582⟩,⟨⟨Z936,Z5101,Z936,Z936⟩,⟨Z1800,Z6536,Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z7528,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3973 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z5138,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1850,Z6668,Z1850,Z1850⟩,⟨Z2705,(R Z7569 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4506 u62 62) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1254,Z5535,Z1254,Z1254⟩,⟨Z2045,Z7087,Z2045,Z2045⟩,⟨(R Z3024 u60 60),(R Z7747 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z491,(R Z4816 u72 72),Z491,Z491⟩,⟨Z1445,Z5738,Z1445,Z1445⟩,⟨(R (R u44 Z2265 44) u60 60),Z7311,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3393⟩,⟨⟨Z714,Z4978,Z714,Z714⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6340 u80 80),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2490 49),(R Z7457 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R (R Z5176 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1924,Z6928,Z1924,Z1924⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7642 u24 24) u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z293,(R (R Z4614 u62 62) u126 126),Z293,Z293⟩,⟨Z1330,(R (R Z5586 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z7150,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3087 124),Z7808,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z509,(R (R (R Z4847 u62 62) u72 72) u126 126),Z509,Z509⟩,⟨(R u29 Z1470 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R Z7369 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩,⟨⟨Z789,Z5005,Z789,Z789⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6408,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7486 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,Z5443,Z1144,Z1144⟩,⟨Z1966,Z6963,Z1966,Z1966⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7663 u24 24),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z357,(R (R Z4732 u62 62) u126 126),Z357,Z357⟩,⟨Z1359,(R (R Z5623 u62 62) u126 126),Z1359,Z1359⟩,⟨(R Z2184 u108 108),Z7204,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z547,(R (R (R Z4874 u62 62) u72 72) u126 126),Z547,Z547⟩,⟨(R u93 Z1497 93),(R Z6185 u24 24),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z7412 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3534⟩,⟨⟨(R Z905 u20 20),Z5046,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1753,(R Z6484 u24 24),Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4363 u62 62) u126 126),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1182,Z5489,Z1182,Z1182⟩,⟨(R u39 Z2000 39),Z7011,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2946,Z7699,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z452 65),(R Z4757 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,Z5679,Z1409,Z1409⟩,⟨Z2235,Z7257,Z2235,Z2235⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u44 Z581 44),(R (R Z4919 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1553,Z6272,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z7435 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3596⟩,⟨⟨(R Z958 u20 20),Z5108,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z6572,Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z7533,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3978 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z5143,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u68 Z1857 68),(R Z6688 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2720 113),Z7588,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z261,Z4536,Z261,Z261⟩,⟨(R u93 Z1287 93),Z5545,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2050 56),Z7092,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3030 124),Z7770,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z497,(R (R (R Z4824 u62 62) u72 72) u126 126),Z497,Z497⟩,⟨(R u124 Z1449 124),Z5746,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2297 45),(R Z7320 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3408⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4982,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1629 u64 64),(R Z6356 u24 24),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2505 49),(R Z7464 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1118 u24 24),(R (R Z5192 u62 62) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,(R Z6935 u80 80),Z1945,Z1945⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7649 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4666 u62 62) u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1343,(R (R Z5596 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2136,(R Z7188 u80 80),Z2136,Z2136⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7814 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z522,(R Z4852 u72 72),Z522,Z522⟩,⟨(R u29 Z1477 29),(R (R Z5855 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z7398 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3493⟩,⟨⟨Z793,Z5011,Z793,Z793⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6444,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z7492,Z2522,Z2522⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,(R (R Z5452 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1971,(R Z6980 u24 24),Z1971,Z1971⟩,⟨(R u56 Z2846 56),(R (R Z7677 u24 24) u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4738 u72 72),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨Z1369,(R (R Z5636 u62 62) u126 126),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z7209,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3242⟩,⟨⟨(R u79 Z555 79),(R Z4888 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1502 29),Z6196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z7421 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3540⟩,⟨⟨(R u84 Z920 84),Z5089,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1761,Z6500,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z7516,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4414 u62 62) u126 126),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1193,(R (R Z5497 u62 62) u126 126),Z1193,Z1193⟩,⟨Z2030,Z7039,Z2030,Z2030⟩,⟨(R u124 Z2976 124),Z7709,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z471,(R Z4763 u72 72),Z471,Z471⟩,⟨Z1414,(R (R Z5700 u62 62) u126 126),Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R Z7271 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3320⟩,⟨⟨Z594,Z4955,Z594,Z594⟩,⟨(R u29 Z1564 29),(R Z6296 u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7440 u80 80),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3616⟩,⟨⟨(R u84 Z967 84),Z5117,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1820 44),Z6592,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2615 113),Z7537,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4007 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),(R (R Z5155 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,⟨(R u56 Z2746 56),Z7625,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z269,Z4550,Z269,Z269⟩,⟨Z1304,Z5558,Z1304,Z1304⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7108 u24 24),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3034 124),(R Z7775 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z501,(R Z4831 u72 72),Z501,Z501⟩,⟨(R u84 Z1453 84),(R (R Z5777 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2301 45),(R Z7341 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3427⟩,⟨⟨(R u79 Z767 79),Z4990,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1647,Z6372,Z1647,Z1647⟩,⟨(R u113 Z2509 113),(R Z7475 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4078,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1124,(R (R Z5429 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1953,(R Z6941 u80 80),Z1953,Z1953⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7654 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z306,(R (R Z4687 u62 62) u126 126),Z306,Z306⟩,⟨Z1350,(R (R Z5606 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2170,(R Z7192 u80 80),Z2170,Z2170⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7846,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z536,(R Z4859 u72 72),Z536,Z536⟩,⟨(R u93 Z1485 93),Z6048,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z7402 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨Z797,Z5022,Z797,Z797⟩,⟨Z1733,(R Z6452 u24 24),Z1733,Z1733⟩,⟨(R u49 Z2526 49),(R Z7502 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4172,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1169 u24 24),(R (R Z5462 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,Z6987,Z1975,Z1975⟩,⟨(R u49 Z2895 49),(R (R Z7686 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,(R Z4742 u72 72),Z406,Z406⟩,⟨Z1383,(R (R Z5652 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u44 Z2199 44),(R Z7228 u24 24),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3255⟩,⟨⟨Z565,(R (R (R Z4903 u62 62) u72 72) u126 126),Z565,Z565⟩,⟨(R u29 Z1508 29),Z6216,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R (R Z7426 u24 24) u80 80),Z2382,Z2382⟩,Z3566⟩,⟨⟨(R u84 Z924 84),Z5093,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1770 39),Z6520,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),Z7523,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4430,Z194,Z194⟩,⟨Z1198,Z5516,Z1198,Z1198⟩,⟨(R u39 Z2035 39),(R Z7068 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2997 u126 126),Z7725,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z478,(R Z4802 u72 72),Z478,Z478⟩,⟨(R (R Z1437 u20 20) u60 60),Z5716,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2246 44),(R Z7298 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3333⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4964 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R Z6305 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2469,(R Z7444 u80 80),Z2469,Z2469⟩,Z3620⟩,⟨⟨Z980,(R (R Z5125 u62 62) u126 126),Z980,Z980⟩,⟨(R u44 Z1826 44),Z6608,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z7542,Z2628,Z2628⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z5133,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1845,Z6656,Z1845,Z1845⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7559,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4471,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1232 84),Z5527,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z7084,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z3020 u60 60),Z7742,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z486,(R (R (R Z4811 u62 62) u72 72) u126 126),Z486,Z486⟩,⟨Z1442,Z5733,Z1442,Z1442⟩,⟨(R u44 Z2255 44),(R Z7308 u24 24),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3375⟩,⟨⟨Z694,Z4973,Z694,Z694⟩,⟨(R u93 Z1592 93),(R Z6328 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),(R Z7451 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z5164,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z6912,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7639 u24 24),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z290,(R (R Z4584 u62 62) u126 126),Z290,Z290⟩,⟨Z1327,(R (R Z5575 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z7128,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3080 124),Z7789,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z506,(R Z4839 u72 72),Z506,Z506⟩,⟨(R u124 Z1458 124),Z5801,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2310 45),Z7356,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3454⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z5000 u62 62) u126 126),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R Z1656 u80 80),Z6396,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),(R Z7483 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4115 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,Z5438,Z1137,Z1137⟩,⟨Z1961,Z6949,Z1961,Z1961⟩,⟨(R Z2835 u120 120),(R (R Z7659 u24 24) u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4704 u62 62) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1356,(R (R Z5615 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2181,(R (R Z7201 u64 64) u80 80),Z2181,Z2181⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z543 79),(R Z4867 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1492 93),(R Z6124 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),(R Z7409 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5040 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R Z6476 u24 24),Z1750,Z1750⟩,⟨(R u49 Z2532 49),(R Z7508 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,(R (R Z5479 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u39 Z1996 39),Z7003,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2934 113),Z7693,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4753 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5670 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2231,Z7240,Z2231,Z2231⟩,(R u124 Z3297 124)⟩,⟨⟨(R u44 Z575 44),Z4911,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1532 93),Z6240,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R (R Z7432 u24 24) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3585⟩,⟨⟨Z953,Z5103,Z953,Z953⟩,⟨(R Z1812 u103 103),Z6548,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z7529,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3974 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z5139,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u68 Z1851 68),(R Z6672 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2708 113),(R Z7576 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4510,Z247,Z247⟩,⟨(R u29 Z1255 29),Z5537,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2046 56),Z7089,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3026 124),(R Z7758 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z492,(R Z4817 u72 72),Z492,Z492⟩,⟨(R u124 Z1446 124),(R (R Z5741 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z7312,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3395⟩,⟨⟨Z716,Z4979,Z716,Z716⟩,⟨Z1606,(R (R Z6345 u64 64) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2492 49),(R Z7459 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4047 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z5177,Z1102,Z1102⟩,⟨Z1936,(R Z6932 u80 80),Z1936,Z1936⟩,⟨(R Z2785 u126 126),(R Z7643 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4615 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1335,Z5588,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z7165,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),Z7809,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z510,(R Z4848 u72 72),Z510,Z510⟩,⟨(R u29 Z1474 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z7376 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩,⟨⟨Z790,Z5006,Z790,Z790⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,Z5445,Z1145,Z1145⟩,⟨Z1967,(R Z6973 u24 24),Z1967,Z1967⟩,⟨(R Z2839 u103 103),(R Z7664 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z362,(R Z4733 u72 72),Z362,Z362⟩,⟨Z1360,Z5624,Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z7205,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨Z548,(R Z4875 u72 72),Z548,Z548⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6187 u24 24),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2356 109),(R Z7413 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3536⟩,⟨⟨(R Z906 u20 20),(R (R Z5049 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1755,(R Z6488 u24 24),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z7512,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4364 u62 62) u126 126),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1183,(R (R Z5492 u62 62) u126 126),Z1183,Z1183⟩,⟨(R u39 Z2001 39),Z7012,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7706,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4758 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1410,(R (R Z5691 u62 62) u126 126),Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z7259,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3317⟩,⟨⟨(R u44 Z584 44),Z4920,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u29 Z1554 29),Z6276,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7436 u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3613⟩,⟨⟨(R Z959 u20 20),(R (R Z5113 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z6580,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z7534,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3998 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),(R (R Z5146 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u68 Z1860 68),Z6696,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2731,(R Z7596 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z262,(R (R Z4546 u62 62) u126 126),Z262,Z262⟩,⟨(R u93 Z1292 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z7093,Z2067,Z2067⟩,⟨(R u124 Z3031 124),Z7771,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z498,(R Z4825 u72 72),Z498,Z498⟩,⟨(R u84 Z1450 84),(R (R Z5752 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2298 45),(R Z7332 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3413⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4984,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6360,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7465 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4068,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1119 u24 24),Z5419,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,(R Z6936 u80 80),Z1946,Z1946⟩,⟨(R u56 Z2791 56),(R Z7650 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4667 u62 62) u126 126),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1344,Z5599,Z1344,Z1344⟩,⟨(R u44 Z2150 44),(R Z7189 u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7816 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z528,(R Z4854 u72 72),Z528,Z528⟩,⟨(R u29 Z1480 29),(R (R Z5862 u62 62) u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2320 109),(R (R Z7399 u24 24) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩,⟨⟨Z794,Z5014,Z794,Z794⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6448 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z7493,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1160,Z5453,Z1160,Z1160⟩,⟨Z1972,(R (R Z6981 u24 24) u64 64),Z1972,Z1972⟩,⟨(R u56 Z2852 56),(R Z7680 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4739 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1370,Z5637,Z1370,Z1370⟩,⟨Z2189,Z7213,Z2189,Z2189⟩,Z3245⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1503 29),Z6200,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),(R (R Z7422 u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3543⟩,⟨⟨(R u84 Z921 84),Z5090,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1762,Z6504,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z7520,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4416 u62 62) u126 126),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1195,(R (R Z5501 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u39 Z2032 39),(R Z7041 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2986 124),Z7710,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z472,(R (R (R Z4766 u62 62) u72 72) u126 126),Z472,Z472⟩,⟨Z1416,(R (R Z5707 u62 62) u126 126),Z1416,Z1416⟩,⟨(R Z2240 u108 108),Z7285,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3324⟩,⟨⟨(R u68 Z599 68),Z4957,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1566 29),(R Z6300 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z7441 u80 80),Z2435,Z2435⟩,Z3617⟩,⟨⟨(R u84 Z969 84),Z5118,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,Z6596,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z7538 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4010 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5156,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6889 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2750 56),(R Z7633 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z272,Z4551,Z272,Z272⟩,⟨Z1307,Z5566,Z1307,Z1307⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7110 u24 24),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z7783,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z502,(R Z4833 u72 72),Z502,Z502⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5778,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2303 45),(R (R Z7342 u24 24) u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3430⟩,⟨⟨(R u79 Z768 79),Z4991,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1650,Z6380,Z1650,Z1650⟩,⟨(R u113 Z2510 113),(R Z7477 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,Z5430,Z1125,Z1125⟩,⟨Z1954,(R Z6942 u80 80),Z1954,Z1954⟩,⟨(R u39 Z2807 39),(R Z7655 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z4688 u62 62) u126 126),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1352,Z5607,Z1352,Z1352⟩,⟨Z2171,(R Z7194 u80 80),Z2171,Z2171⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7848 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z537 u15 15),(R Z4861 u72 72),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1486 93),Z6060,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7403 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5024,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z6456 u24 24),Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R Z7503 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4182 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1170 u24 24),Z5463,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1976,(R Z6991 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2921 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4744 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z5654,Z1386,Z1386⟩,⟨Z2209,(R Z7229 u24 24),Z2209,Z2209⟩,Z3260⟩,⟨⟨Z568,Z4906,Z568,Z568⟩,⟨(R u93 Z1527 93),Z6220,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R (R Z7428 u24 24) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3572⟩,⟨⟨Z926,Z5095,Z926,Z926⟩,⟨(R u39 Z1782 39),Z6524,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2578 49),Z7525,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4450,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1199,(R (R Z5519 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z7071 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2999,Z7733,Z2999,Z2999⟩⟩,⟨⟨Z481,(R Z4803 u72 72),Z481,Z481⟩,⟨(R (R Z1438 u20 20) u60 60),Z5720,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2247 44),(R Z7299 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4965,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6307 u80 80),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2475,(R Z7445 u80 80),Z2475,Z2475⟩,Z3632⟩,⟨⟨Z988,Z5126,Z988,Z988⟩,⟨(R u44 Z1829 44),Z6613,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2634 56),Z7543,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28625 ok28625)
